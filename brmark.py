#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
BrMark - Editor Markdown Bidirecional (WYSIWYG)

Editor de texto desktop com sincronização bidirecional entre visualização
Rich Text (WYSIWYG) e código fonte Markdown, inspirado no fluxo de trabalho
de abas do Microsoft FrontPage.

Autor: Anderson Marques
Versão: 1.5
Licença: GPL v3
"""

import base64
import bisect
import filecmp
import functools
import itertools
import json
import math
import os
import re
import shutil
import sys
import unicodedata
import uuid
import xml.etree.ElementTree as etree
from datetime import datetime
from html import escape as escape_html
from html import unescape as unescape_html

import markdown
from bs4 import BeautifulSoup, Comment, NavigableString
from markdown.inlinepatterns import InlineProcessor, SimpleTagInlineProcessor
from markdown.util import AtomicString
from markdownify import MarkdownConverter, abstract_inline_conversion

try:  # realce de código (opcional: sem o Pygments, os blocos ficam sem cores)
    from pygments.lexers import get_lexer_by_name, get_lexer_for_filename
    from pygments.token import STANDARD_TYPES, Token
    from pygments.util import ClassNotFound
except ImportError:
    get_lexer_by_name = get_lexer_for_filename = Token = None
    STANDARD_TYPES, ClassNotFound = {}, Exception

try:  # fórmulas LaTeX desenhadas (opcional: sem ele, aparece o código da fórmula)
    import ziamath

    ziamath.config.svg2 = False  # SVG 1.1 (xlink:href): o que o leitor de SVG do Qt entende
except Exception:
    ziamath = None
from PyQt6.QtCore import (
    QBuffer,
    QByteArray,
    QCoreApplication,
    QDir,
    QEvent,
    QIODevice,
    QLibraryInfo,
    QLineF,
    QLocale,
    QMarginsF,
    QMimeData,
    QPoint,
    QPointF,
    QRectF,
    QSettings,
    QSize,
    QSizeF,
    Qt,
    QTranslator,
    QUrl,
    QT_TRANSLATE_NOOP,
    QThread,
    QTimer,
    pyqtSignal,
)
from PyQt6.QtGui import (
    QFileSystemModel,
    QAbstractTextDocumentLayout,
    QAction,
    QActionGroup,
    QBrush,
    QColor,
    QCursor,
    QDesktopServices,
    QFont,
    QFontDatabase,
    QFontInfo,
    QFontMetricsF,
    QIcon,
    QIconEngine,
    QImage,
    QImageReader,
    QKeySequence,
    QPageLayout,
    QPageSize,
    QPainter,
    QPalette,
    QPdfWriter,
    QPen,
    QPixmap,
    QSyntaxHighlighter,
    QTextBlockFormat,
    QTextCharFormat,
    QTextCursor,
    QTextDocument,
    QTextDocumentFragment,
    QTextFormat,
    QTextFrameFormat,
    QTextImageFormat,
    QTextLength,
    QTextListFormat,
    QTextTable,
    QTextTableCellFormat,
)
from PyQt6.QtWidgets import (
    QApplication,
    QCheckBox,
    QComboBox,
    QCompleter,
    QDialog,
    QDialogButtonBox,
    QDockWidget,
    QFileDialog,
    QFormLayout,
    QHBoxLayout,
    QHeaderView,
    QInputDialog,
    QLabel,
    QLayout,
    QLineEdit,
    QMainWindow,
    QMessageBox,
    QPlainTextEdit,
    QPushButton,
    QSpinBox,
    QTabWidget,
    QTableWidget,
    QTableWidgetItem,
    QTextEdit,
    QToolBar,
    QToolButton,
    QToolTip,
    QTreeView,
    QTreeWidget,
    QTreeWidgetItem,
    QVBoxLayout,
    QWidget,
)

APP_NAME = "BrMark"
APP_ICON_NAME = "brmark"
APP_VERSION = "1.5"
APP_AUTHOR = "Anderson Marques"
APP_LICENSE = "GPL v3"

# Índices das abas
TAB_VISUAL = 0
TAB_MARKDOWN = 1

# Extensões usadas na conversão Markdown -> HTML
MD_EXTENSIONS = ["extra", "sane_lists", "nl2br"]

# Margem (px) usada para representar citações (blockquote) no QTextEdit.
QUOTE_MARGIN = 40

# Tachado (~~texto~~): o `markdown` + `extra` não suporta; um processador de
# texto do próprio Python-Markdown o converte em <s> (respeitando blocos de
# código e escapes). Usa-se <s> (e não <del>) porque o QTextEdit de versões do
# Qt anteriores à 6.11 não renderiza <del>.
_STRIKE_PATTERN = r"(~~)(?=\S)(.+?)(?<=\S)~~"
# Fórmulas, com as regras do Pandoc/Typora: "$" seguido de não espaço abre;
# "$" precedido de não espaço e não seguido de dígito fecha (assim "R$ 10"
# e "R$10 e R$20" continuam texto).
_MATH_DISPLAY_PATTERN = r"(?<!\\)\$\$(.+?)(?<!\\)\$\$"
_MATH_INLINE_PATTERN = r"(?<![\\$])\$(?=[^\s$])(.+?)(?<=[^\s\\])\$(?![\d$])"
_MATH_TEXT_RE = re.compile(f"(?:{_MATH_DISPLAY_PATTERN})|(?:{_MATH_INLINE_PATTERN})", re.S)
# Itens de tarefa gerados pelo `markdown` (texto literal) -> classes do Qt.
# O item pode vir embrulhado em <p> quando a lista tem linhas em branco.
_TASK_UNCHECKED_RE = re.compile(r"<li>(\s*<p>)?\s*\[ \]\s*")
_TASK_CHECKED_RE = re.compile(r"<li>(\s*<p>)?\s*\[[xX]\]\s*")

# Tamanho dos ícones da barra de formatação (padrão "pequeno" do LibreOffice).
TOOLBAR_ICON_SIZE = 22


# ---------------------------------------------------------------------- #
# Idiomas (internacionalização)
# ---------------------------------------------------------------------- #
# Os textos do programa estão em inglês no código; as traduções ficam em
# locales/brmark_<idioma>.qm (ex.: brmark_pt_BR.qm), geradas a partir dos
# arquivos editáveis brmark_<idioma>.ts (pylupdate6 + lrelease).
LOCALES_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "locales")
_TRANSLATION_FILE_RE = re.compile(r"brmark_([A-Za-z]{2,3}(?:_[A-Za-z0-9]{2,4})?)\.qm")
FALLBACK_LANGUAGE = "en_US"
# Cada tradução traz, como tradução deste texto, o nome do próprio idioma
# (ex.: "Português (Brasil)"); é o que aparece no menu Arquivo → Idiomas.
LANGUAGE_NAME_SOURCE = QT_TRANSLATE_NOOP("LanguageName", "English (United States)")
_current_language = FALLBACK_LANGUAGE
_installed_translators = []


def translate(context, text):
    """Texto no idioma atual (para funções fora das classes do Qt)."""
    return QCoreApplication.translate(context, text)


# Atalho Alt no estilo do chinês/japonês/coreano: "打开(&O)..." (a letra latina
# vai entre parênteses, depois do texto).
_CJK_MNEMONIC_RE = re.compile(r"\s*\(&[^&\s)]\)")


def plain_action_text(text):
    """Texto de menu para dicas: sem o atalho Alt (&) nem as reticências.

    "Salvar &Como..." -> "Salvar Como"; "打开(&O)..." -> "打开".
    """
    text = _CJK_MNEMONIC_RE.sub("", text)
    text = text.replace("&&", "\0").replace("&", "").replace("\0", "&")
    return text.rstrip(".…").rstrip()


def _translation_path(code):
    return os.path.join(LOCALES_DIR, f"brmark_{code}.qm")


def available_languages():
    """Códigos dos idiomas (pt_BR, en_US...) com tradução em locales/."""
    try:
        names = os.listdir(LOCALES_DIR)
    except OSError:
        return []
    codes = [match.group(1) for match in map(_TRANSLATION_FILE_RE.fullmatch, names) if match]
    return sorted(codes, key=lambda code: language_name(code).lower())


def language_name(code):
    """Nome do idioma escrito no próprio idioma (vem do arquivo de tradução)."""
    translator = QTranslator()
    if translator.load(_translation_path(code)):
        name = translator.translate("LanguageName", LANGUAGE_NAME_SOURCE)
        if name:
            return name
    locale = QLocale(code)
    name = f"{locale.nativeLanguageName()} ({locale.nativeTerritoryName()})"
    return name[:1].upper() + name[1:]


def detect_language(available):
    """Idioma do sistema que tem tradução: o exato (pt_BR), senão o mesmo
    idioma de outro país (pt_PT -> pt_BR), senão o inglês."""
    if not available:
        return None
    by_lower = {code.lower(): code for code in available}
    system = QLocale.system()
    preferences = [name.replace("-", "_") for name in system.uiLanguages()] + [system.name()]
    for preference in preferences:
        if preference.lower() in by_lower:
            return by_lower[preference.lower()]
    for preference in preferences:
        language = preference.split("_")[0].lower()
        for code in available:
            if code.split("_")[0].lower() == language:
                return code
    return FALLBACK_LANGUAGE if FALLBACK_LANGUAGE in available else available[0]


def app_settings():
    """Configurações do usuário (~/.config/BrMark/BrMark.conf)."""
    return QSettings(APP_NAME, APP_NAME)


def startup_language():
    """Idioma ao abrir: o salvo; na primeira execução (ou se o arquivo dele
    sumiu), o do sistema, que passa a ser o salvo."""
    settings = app_settings()
    available = available_languages()
    saved = settings.value("language", "", type=str)
    if saved in available:
        return saved
    code = detect_language(available)
    if code:
        settings.setValue("language", code)
        settings.sync()
    return code


def apply_language(code):
    """Troca a tradução do BrMark e a do próprio Qt (menus padrão, diálogos)."""
    global _current_language
    app = QCoreApplication.instance()
    for translator in _installed_translators:
        app.removeTranslator(translator)
    _installed_translators.clear()
    if code:
        own = QTranslator(app)
        if own.load(_translation_path(code)):
            app.installTranslator(own)
            _installed_translators.append(own)
        qt = QTranslator(app)
        if qt.load(QLocale(code), "qtbase", "_", QLibraryInfo.path(QLibraryInfo.LibraryPath.TranslationsPath)):
            app.installTranslator(qt)
            _installed_translators.append(qt)
    _current_language = code or FALLBACK_LANGUAGE


def current_language():
    return _current_language


def images_dir_name():
    """Pasta, ao lado do .md, onde ficam as imagens (nome no idioma atual)."""
    return translate("BrMark", "images")

# Tabelas (estilo GFM): a primeira linha é sempre o cabeçalho; não há células
# mescladas nem tabelas aninhadas; quebras de linha na célula viram <br>.
TABLE_CELL_PADDING = 5
TABLE_MARGIN = 6
TABLE_BORDER_WIDTH = 1
# Cinza médio para as bordas: legível tanto no tema claro quanto no escuro.
TABLE_BORDER_COLOR = QColor(136, 136, 136)
# Fundo do cabeçalho: cinza translúcido, que se mistura ao fundo do tema.
TABLE_HEADER_BACKGROUND = QColor(128, 128, 128, 56)
# Tags HTML escritas como texto (ex.: "<b>", "</span>", "<br/>", "<!-- -->"),
# removidas do que é colado numa célula de tabela.
_HTML_TAG_RE = re.compile(
    r"<!--.*?-->|</?([A-Za-z][A-Za-z0-9-]*)(?:\s[^<>]*)?/?>", re.DOTALL
)
# Tags que separam palavras (quebras e blocos): viram espaço ao remover.
_HTML_BREAK_TAGS = {
    "br", "p", "div", "li", "ul", "ol", "tr", "td", "th", "table", "hr",
    "h1", "h2", "h3", "h4", "h5", "h6", "blockquote", "pre", "dt", "dd",
}
# Elementos de bloco achatados (unidos por <br>) dentro de uma célula.
_CELL_BLOCK_TAGS = [
    "p", "div", "pre", "blockquote", "ul", "ol", "li", "dl", "dt", "dd",
    "h1", "h2", "h3", "h4", "h5", "h6",
]


# ---------------------------------------------------------------------- #
# Ícones duotone
# ---------------------------------------------------------------------- #
# Cada ícone é um SVG 24x24 com duas camadas de cor:
#   {fg} -> traço principal, na cor do texto do tema (contraste máximo);
#   {ac} -> camada secundária, na cor de destaque do tema.
# As cores são lidas da paleta do Qt no momento de desenhar, então os ícones
# acompanham automaticamente a troca entre tema claro e escuro.
_SVG_HEADER = (
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 24 24" fill="none" '
    'stroke-linecap="round" stroke-linejoin="round">'
)

# Título (H) + dígito, usado pelos ícones Título 1/2/3.
_HEADING_H = '<path d="M3.5 6v12M11.5 6v12M3.5 12h8" stroke="{fg}" stroke-width="2.4"/>'
_HEADING_DIGITS = {
    1: "M15.5 9.5l3-2.5v11",
    2: "M15.5 9.5a2.75 2.75 0 1 1 4.6 2L15.5 18h5.5",
    3: "M15.5 7h5l-2.8 3.8a3.6 3.6 0 1 1-2.6 6.3",
}

# Aspas (citação): forma "66" preenchida.
_QUOTE_MARK = (
    "M3.5 14.2a3.3 3.3 0 1 0 3.3-3.3h-.2c.4-1.8 1.6-3 3.4-3.6V5.2"
    "C6.2 5.8 3.5 9 3.5 14.2z"
)

ICON_SVGS = {
    # B: contorno no tom principal, bojos preenchidos no tom de destaque.
    "bold": (
        '<path d="M7 5h5.5a3.5 3.5 0 0 1 0 7H7zM7 12h6.5a3.5 3.5 0 0 1 0 7H7z" '
        'fill="{ac}" fill-opacity=".35" stroke="{fg}" stroke-width="2.4"/>'
    ),
    # I: haste inclinada principal, serifas em destaque.
    "italic": (
        '<path d="M11 5h8M5 19h8" stroke="{ac}" stroke-width="2.2"/>'
        '<path d="M15 5L9 19" stroke="{fg}" stroke-width="2.6"/>'
    ),
    # S cortado por uma linha de destaque.
    "strike": (
        '<path d="M16.5 7.5C16 6 14.3 5 12 5 9.2 5 7.5 6.4 7.5 8.4c0 1.5 1 2.5 3 3.1'
        'M7.5 16.5C8 18 9.7 19 12 19c2.8 0 4.5-1.4 4.5-3.4 0-.9-.3-1.6-.9-2.1" '
        'stroke="{fg}" stroke-width="2.3"/>'
        '<path d="M3.5 12h17" stroke="{ac}" stroke-width="2.4"/>'
    ),
    # Marca-texto: caneta inclinada sobre uma faixa de destaque.
    "highlight": (
        '<path d="M3.5 20.5h17" stroke="{ac}" stroke-width="3"/>'
        '<path d="M14.6 3.8l5.6 5.6-8 8H6.6v-5.6z" fill="{ac}" fill-opacity=".35" '
        'stroke="{fg}" stroke-width="2.1" stroke-linejoin="round"/>'
        '<path d="M10.8 7.6l5.6 5.6" stroke="{fg}" stroke-width="2.1"/>'
    ),
    "h1": _HEADING_H + '<path d="%s" stroke="{ac}" stroke-width="2.3"/>' % _HEADING_DIGITS[1],
    "h2": _HEADING_H + '<path d="%s" stroke="{ac}" stroke-width="2.3"/>' % _HEADING_DIGITS[2],
    "h3": _HEADING_H + '<path d="%s" stroke="{ac}" stroke-width="2.3"/>' % _HEADING_DIGITS[3],
    # Marcadores em destaque + linhas de texto.
    "list-bullet": (
        '<circle cx="5" cy="6.5" r="1.9" fill="{ac}"/>'
        '<circle cx="5" cy="12" r="1.9" fill="{ac}"/>'
        '<circle cx="5" cy="17.5" r="1.9" fill="{ac}"/>'
        '<path d="M10 6.5h10.5M10 12h10.5M10 17.5h10.5" stroke="{fg}" stroke-width="2.2"/>'
    ),
    # Números 1/2/3 em destaque + linhas de texto.
    "list-numbered": (
        '<path d="M3.6 4.6l1.6-1.1v5M3.4 10.8a1.6 1.6 0 1 1 2.6 1.3L3.4 15h3'
        'M3.4 17h3l-1.5 1.8a1.7 1.7 0 1 1-1.5 2.6" stroke="{ac}" stroke-width="1.6"/>'
        '<path d="M10 6h10.5M10 12.5h10.5M10 19h10.5" stroke="{fg}" stroke-width="2.2"/>'
    ),
    # Caixas de seleção (uma marcada) + linhas de texto.
    "list-task": (
        '<rect x="2.8" y="3.8" width="6.4" height="6.4" rx="1.6" '
        'fill="{ac}" fill-opacity=".35" stroke="{ac}" stroke-width="1.6"/>'
        '<path d="M4.3 7.1l1.3 1.3 2.4-2.6" stroke="{fg}" stroke-width="1.8"/>'
        '<rect x="2.8" y="13.8" width="6.4" height="6.4" rx="1.6" '
        'stroke="{ac}" stroke-width="1.6"/>'
        '<path d="M12.5 7h8M12.5 17h8" stroke="{fg}" stroke-width="2.2"/>'
    ),
    # Aspas: a primeira no tom principal, a segunda em destaque.
    "quote": (
        '<path d="%s" fill="{fg}"/>' % _QUOTE_MARK
        + '<path d="%s" fill="{ac}" transform="translate(10 0)"/>' % _QUOTE_MARK
        + '<path d="M3.5 21h17" stroke="{ac}" stroke-width="1.6" stroke-opacity=".6"/>'
    ),
    # </> : chevrons principais, barra em destaque.
    "code": (
        '<path d="M7.5 7l-5 5 5 5M16.5 7l5 5-5 5" stroke="{fg}" stroke-width="2.3"/>'
        '<path d="M14 4.5l-4 15" stroke="{ac}" stroke-width="2.3"/>'
    ),
    # Elos de corrente: um no tom principal, outro em destaque.
    "link": (
        '<path d="M10.6 13.4a4 4 0 0 0 5.66 0l3.54-3.54a4 4 0 0 0-5.66-5.66l-1.06 1.06" '
        'stroke="{fg}" stroke-width="2.3"/>'
        '<path d="M13.4 10.6a4 4 0 0 0-5.66 0l-3.54 3.54a4 4 0 0 0 5.66 5.66l1.06-1.06" '
        'stroke="{ac}" stroke-width="2.3"/>'
    ),
    # Quadro com montanhas e sol em destaque.
    "image": (
        '<rect x="3" y="4.5" width="18" height="15" rx="2.2" stroke="{fg}" stroke-width="2"/>'
        '<path d="M4.5 18l5-5.2 3.4 3.4 2.4-2.4 4.2 4.2z" fill="{ac}" stroke="{ac}" '
        'stroke-width="1.2"/>'
        '<circle cx="15.6" cy="9.2" r="1.9" fill="{ac}"/>'
    ),
    # Grade com a linha de cabeçalho em destaque.
    "table-insert": (
        '<path d="M3 9.5V6.2A2.2 2.2 0 0 1 5.2 4h13.6A2.2 2.2 0 0 1 21 6.2V9.5z" '
        'fill="{ac}"/>'
        '<rect x="3" y="4" width="18" height="16" rx="2.2" stroke="{fg}" stroke-width="2"/>'
        '<path d="M3 9.5h18M3 14.75h18M9 9.5V20M15 9.5V20" stroke="{fg}" stroke-width="1.6"/>'
    ),
    # Grade menor + lápis em destaque.
    "table-draw": (
        '<path d="M2.5 6.5V4.8A1.8 1.8 0 0 1 4.3 3h9.4a1.8 1.8 0 0 1 1.8 1.8v1.7z" '
        'fill="{ac}"/>'
        '<rect x="2.5" y="3" width="13" height="11" rx="1.8" stroke="{fg}" stroke-width="1.8"/>'
        '<path d="M2.5 6.5h13M2.5 10.25h13M6.83 6.5V14M11.17 6.5V14" '
        'stroke="{fg}" stroke-width="1.3"/>'
        '<path d="M11.5 21.5l3.81-1.13 6.72-6.72-2.68-2.68-6.72 6.72z" '
        'fill="{ac}" stroke="{fg}" stroke-width="1.4"/>'
        '<path d="M12.63 17.69l2.68 2.68" stroke="{fg}" stroke-width="1.2"/>'
    ),
}

# Cursor "lápis" do modo Desenhar tabela (32x32, ponta em 3,29). Lápis amarelo
# com contorno escuro e halo branco: visível em fundos claros e escuros.
_PENCIL_CURSOR_SVG = (
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 32 32" '
    'stroke-linejoin="round">'
    '<path d="M3 29L10.21 26.31 25.77 10.75 21.25 6.23 5.69 21.79z" '
    'fill="none" stroke="#ffffff" stroke-width="3.2"/>'
    '<path d="M10.21 26.31L21.52 15 17 10.48 5.69 21.79z" '
    'fill="#f2c14e" stroke="#202020"/>'
    '<path d="M3 29L10.21 26.31 5.69 21.79z" fill="#f3dfc1" stroke="#202020"/>'
    '<path d="M3 29L6.09 27.85 4.15 25.91z" fill="#202020"/>'
    '<path d="M21.52 15L22.94 13.58 18.42 9.06 17 10.48z" '
    'fill="#b8b8b8" stroke="#202020"/>'
    '<path d="M22.94 13.58L25.77 10.75 21.25 6.23 18.42 9.06z" '
    'fill="#e88fa0" stroke="#202020"/>'
    "</svg>"
)
_PENCIL_HOTSPOT = (3, 29)


def _relative_luminance(color):
    def channel(c):
        c = c / 255.0
        return c / 12.92 if c <= 0.03928 else ((c + 0.055) / 1.055) ** 2.4

    return (
        0.2126 * channel(color.red())
        + 0.7152 * channel(color.green())
        + 0.0722 * channel(color.blue())
    )


def _contrast_ratio(a, b):
    la, lb = _relative_luminance(a), _relative_luminance(b)
    hi, lo = max(la, lb), min(la, lb)
    return (hi + 0.05) / (lo + 0.05)


def duotone_colors(mode=QIcon.Mode.Normal):
    """Devolve as cores (principal, destaque) conforme o tema atual.

    O tom principal é a cor do texto dos botões; o de destaque é a cor de
    realce do tema. Se o destaque tiver pouco contraste com o fundo (tema
    claro com realce muito claro, por exemplo), usa-se o tom principal
    esmaecido, garantindo legibilidade em qualquer tema.
    """
    pal = QApplication.palette()
    disabled = mode == QIcon.Mode.Disabled
    group = QPalette.ColorGroup.Disabled if disabled else QPalette.ColorGroup.Active
    background = pal.color(group, QPalette.ColorRole.Window)
    fg = QColor(pal.color(group, QPalette.ColorRole.ButtonText))
    accent = QColor(pal.color(group, QPalette.ColorRole.Highlight))

    if disabled or _contrast_ratio(accent, background) < 2.0:
        # Tom principal esmaecido sobre o fundo (cor sólida: o renderizador
        # SVG do Qt não suporta rgba()).
        accent = _mix(fg, background, 0.55)
    return fg, accent


def _mix(a, b, weight):
    """Mistura as cores ``a`` e ``b`` (``weight`` = proporção de ``a``)."""
    return QColor(
        round(a.red() * weight + b.red() * (1 - weight)),
        round(a.green() * weight + b.green() * (1 - weight)),
        round(a.blue() * weight + b.blue() * (1 - weight)),
    )


def _svg_color(color):
    return color.name()


def render_svg(svg, size):
    """Renderiza um SVG (texto) em um QPixmap do tamanho pedido."""
    # Usa o plugin de imagem SVG do Qt (pacote qt6-svg-plugins).
    buffer = QBuffer()
    buffer.setData(QByteArray(svg.encode("utf-8")))
    buffer.open(QIODevice.OpenModeFlag.ReadOnly)
    reader = QImageReader(buffer, b"svg")
    reader.setScaledSize(size)
    image = reader.read()
    if image.isNull():
        pixmap = QPixmap(size)
        pixmap.fill(Qt.GlobalColor.transparent)
        return pixmap
    return QPixmap.fromImage(image)


def pencil_cursor():
    """Cursor em forma de lápis (modo Desenhar tabela)."""
    screen = QApplication.primaryScreen()
    dpr = screen.devicePixelRatio() if screen else 1.0
    pixmap = render_svg(_PENCIL_CURSOR_SVG, QSize(round(32 * dpr), round(32 * dpr)))
    pixmap.setDevicePixelRatio(dpr)
    return QCursor(pixmap, *_PENCIL_HOTSPOT)


class DuotoneIconEngine(QIconEngine):
    """Renderiza um ícone SVG duotone com as cores da paleta corrente."""

    def __init__(self, name):
        super().__init__()
        self._name = name

    def clone(self):
        return DuotoneIconEngine(self._name)

    def _render(self, size, mode):
        fg, accent = duotone_colors(mode)
        svg = (
            _SVG_HEADER
            + ICON_SVGS[self._name].replace("{fg}", _svg_color(fg)).replace(
                "{ac}", _svg_color(accent)
            )
            + "</svg>"
        )
        return render_svg(svg, size)

    def pixmap(self, size, mode, state):
        return self._render(size, mode)

    def paint(self, painter, rect, mode, state):
        dpr = painter.device().devicePixelRatioF() if painter.device() else 1.0
        pixmap = self._render(
            QSize(round(rect.width() * dpr), round(rect.height() * dpr)), mode
        )
        pixmap.setDevicePixelRatio(dpr)
        painter.drawPixmap(rect, pixmap)


def duotone_icon(name):
    return QIcon(DuotoneIconEngine(name))


# ---------------------------------------------------------------------- #
# Tabelas: conversão entre HTML e Markdown
# ---------------------------------------------------------------------- #
def new_markdown(highlight=False, export=False):
    """Cria o conversor Markdown -> HTML usado pelo editor.

    Tabelas só com cabeçalho são válidas no Markdown (GFM), mas a extensão
    ``tables`` acrescenta uma linha vazia ao corpo delas, o que faria uma
    tabela de uma linha ganhar uma linha extra a cada troca de aba. Essa linha
    é desativada aqui (se a biblioteca não tiver o método, nada muda).

    ``highlight``: blocos de código coloridos pelo Pygments (classes CSS de
    ``code_highlight_css``); ``export``: fórmulas como SVG na página. Os dois
    são usados ao exportar HTML; no editor, a fórmula vira uma imagem
    desenhada pela aba Visual (``MathInlineProcessor``).
    """
    extensions, configs = list(MD_EXTENSIONS), {}
    if highlight and code_highlighting_available():
        extensions.append("codehilite")
        configs["codehilite"] = {"css_class": "codehilite", "guess_lang": False}
    md = markdown.Markdown(extensions=extensions, extension_configs=configs)
    md.inlinePatterns.register(SimpleTagInlineProcessor(_STRIKE_PATTERN, "s"), "brmark_strike", 55)
    md.inlinePatterns.register(HighlightInlineProcessor(_HIGHLIGHT_PATTERN, md, export), "brmark_highlight", 54)
    # Fórmulas: depois do código inline (190, o "$" no código é texto) e antes
    # dos escapes (180, o LaTeX tem barras invertidas).
    md.inlinePatterns.register(MathInlineProcessor(_MATH_DISPLAY_PATTERN, md, True, export), "brmark_math_display", 186)
    md.inlinePatterns.register(MathInlineProcessor(_MATH_INLINE_PATTERN, md, False, export), "brmark_math_inline", 185)
    # "\~", "\<" e "\$" também são escapes válidos (o BrMark os grava para que
    # "~~", uma "<tag>" ou um "$" digitados continuem texto ao reabrir).
    for char in ("~", "<", "$", "="):
        if char not in md.ESCAPED_CHARS:
            md.ESCAPED_CHARS.append(char)
    blockprocessors = md.parser.blockprocessors
    if "table" in blockprocessors:
        processor = blockprocessors["table"]
        if hasattr(processor, "_build_empty_row"):
            processor._build_empty_row = lambda *args, **kwargs: None
    return md


class BrMarkConverter(MarkdownConverter):
    """markdownify com escapes extras: o que é texto literal na aba Visual
    continua literal no arquivo (não vira formatação ao reabrir).

    O markdownify já escapa * e _; aqui também crases, "~~", "[texto](...)"
    e "<tag>". Marcas no início de linha (#, >, -, 1.) são tratadas em
    ``_escape_line_starts``, que conhece o contexto do parágrafo.
    """

    def __init__(self, **options):
        options.setdefault("heading_style", "ATX")
        options.setdefault("bullets", "-")
        # Imagens em títulos e células continuam imagens (não só o texto alt).
        options.setdefault("keep_inline_images_in", ["h1", "h2", "h3", "h4", "h5", "h6", "td", "th"])
        # Linguagem do bloco de código (```python), marcada por annotate_code_html.
        options.setdefault("code_language_callback", lambda pre: pre.get("data-brmark-lang") or None)
        super().__init__(**options)

    convert_mark = abstract_inline_conversion(lambda self: "==")

    def convert_img(self, el, text, *args, **kwargs):
        formula = formula_from_url(el.get("src") or "")
        if formula is not None:
            return formula_markdown(*formula)  # o LaTeX exatamente como foi escrito
        return super().convert_img(el, text, *args, **kwargs)

    def escape(self, text, *args, **kwargs):
        text = super().escape(text, *args, **kwargs)
        if not text:
            return text
        if "$" in text:
            # "$" que formariam uma fórmula ao reabrir (raro: "R$ 10" não forma).
            text = _MATH_TEXT_RE.sub(lambda match: match.group(0).replace("$", "\\$"), text)
        if "==" in text:
            # "==" que formariam marca-texto ao reabrir ("a == b" não forma).
            text = _HIGHLIGHT_TEXT_RE.sub(lambda match: "\\=\\=" + match.group(1) + "\\=\\=", text)
        text = text.replace("`", "\\`")
        text = text.replace("~~", "\\~\\~")
        text = re.sub(r"\[(?=[^\]\n]*\]\()", r"\\[", text)
        return re.sub(r"<(?=[A-Za-z/!?])", r"\\<", text)


# Marcas que, no início de uma linha, o Markdown leria como bloco.
_LINE_START_ESCAPES = [
    (re.compile(r"^(\s*)(#)"), r"\1\\\2"),  # título (nem precisa de espaço)
    (re.compile(r"^(\s*)(>)"), r"\1\\\2"),  # citação
    (re.compile(r"^(\s*)([-+])(?=\s|$|-+\s*$)"), r"\1\\\2"),  # lista, linha horizontal
    (re.compile(r"^(\s*)(\d{1,9})([.)])(?=\s|$)"), r"\1\2\\\3"),  # lista numerada
]


def _escape_line_starts(soup):
    """Protege marcas literais no início de parágrafos, itens e linhas.

    Um "# " ou "- " que ficou como texto na aba Visual (ex.: desfeito com
    Ctrl+Z) seria lido como título/lista ao reabrir; vira "\\# ", "\\- " etc.
    """
    for element in soup.find_all(["p", "li"]):
        if element.find_parent(["pre", "table"]) is not None:
            continue
        first = next(
            (c for c in element.children if not (isinstance(c, NavigableString) and not c.strip())),
            None,
        )
        starts = [first] if isinstance(first, NavigableString) else []
        starts += [
            br.next_sibling for br in element.find_all("br", recursive=False)
            if isinstance(br.next_sibling, NavigableString)
        ]
        for string in starts:
            text = str(string)
            for pattern, replacement in _LINE_START_ESCAPES:
                text = pattern.sub(replacement, text, count=1)
            classes = element.get("class") or []
            if (
                string is first
                and element.name == "li"
                and "checked" not in classes
                and "unchecked" not in classes
            ):
                # "[ ] texto" literal num item comum não pode virar tarefa.
                text = re.sub(r"^(\s*)\[(?=[ xX]\])", r"\1&#91;", text)
            if text != str(string):
                string.replace_with(text)


def _display_width(text):
    """Largura do texto em colunas de fonte monoespaçada (CJK/emoji = 2)."""
    width = 0
    for char in text:
        if unicodedata.combining(char):
            continue
        width += 2 if unicodedata.east_asian_width(char) in ("W", "F") else 1
    return width


def _escape_table_pipes(text):
    """Escapa "|" (o separador de células) como "\\|", preservando barras."""
    return re.sub(r"(\\*)\|", lambda m: m.group(1) * 2 + "\\|", text)


def _int_attr(tag, name):
    try:
        return max(1, int(tag.get(name) or 1))
    except (TypeError, ValueError):
        return 1


def _cell_alignment(cell):
    """Alinhamento horizontal explícito de uma célula HTML (ou None)."""
    for tag in (cell.find(["p", "div"]), cell):
        if tag is None:
            continue
        match = re.search(r"text-align:\s*(left|center|right)", tag.get("style") or "")
        value = match.group(1) if match else (tag.get("align") or "").lower()
        if value in ("left", "center", "right"):
            return value
    return None


def _cell_to_markdown(cell, header, br_token):
    """Converte o conteúdo de uma célula em Markdown de uma única linha."""
    fragment = BeautifulSoup(cell.decode_contents(), "html.parser")
    # Tabelas aninhadas não existem no Markdown: mantém apenas o texto.
    for nested in fragment.find_all("table"):
        nested.replace_with(" ".join(nested.get_text(" ").split()))
    if header:
        # O negrito do cabeçalho é implícito (vem da própria tabela).
        for tag in fragment.find_all(["strong", "b"]):
            tag.unwrap()
    # Quebras de linha e blocos (parágrafos, itens...) viram <br>.
    for br in fragment.find_all("br"):
        br.replace_with(br_token)
    for block in fragment.find_all(_CELL_BLOCK_TAGS):
        block.insert_after(br_token)
        block.unwrap()
    text = BrMarkConverter().convert(str(fragment))
    lines = [" ".join(part.split()) for part in text.split(br_token)]
    while lines and not lines[0]:
        lines.pop(0)
    while lines and not lines[-1]:
        lines.pop()
    return _escape_table_pipes("<br>".join(lines))


def _format_markdown_table(grid, aligns):
    """Monta a tabela Markdown com as colunas alinhadas (legível no código)."""
    widths = [max([3] + [_display_width(row[c]) for row in grid]) for c in range(len(aligns))]

    def pad(text, width, align):
        gap = width - _display_width(text)
        if align == "right":
            return " " * gap + text
        if align == "center":
            return " " * (gap // 2) + text + " " * (gap - gap // 2)
        return text + " " * gap

    def rule(width, align):
        if align == "center":
            return ":" + "-" * (width - 2) + ":"
        if align == "right":
            return "-" * (width - 1) + ":"
        if align == "left":
            return ":" + "-" * (width - 1)
        return "-" * width

    def line(cells):
        return "| " + " | ".join(cells) + " |"

    def row_line(row):
        return line(pad(text, widths[c], aligns[c]) for c, text in enumerate(row))

    lines = [row_line(grid[0]), line(rule(widths[c], aligns[c]) for c in range(len(aligns)))]
    lines.extend(row_line(row) for row in grid[1:])
    return "\n".join(lines)


def _table_to_markdown(table, br_token, replacements=None):
    """Converte um elemento <table> (BeautifulSoup) em tabela Markdown (GFM)."""
    rows = [tr for tr in table.find_all("tr") if tr.find_parent("table") is table]
    grid, aligns, covered = [], {}, set()
    for r, tr in enumerate(rows):
        row, col = [], 0
        for cell in tr.find_all(["td", "th"], recursive=False):
            while (r, col) in covered:
                row.append("")
                col += 1
            if r == 0:
                aligns[col] = _cell_alignment(cell)
            text = _cell_to_markdown(cell, r == 0, br_token)
            for old, new in (replacements or {}).items():
                text = text.replace(old, new)
            row.append(text)
            colspan, rowspan = _int_attr(cell, "colspan"), _int_attr(cell, "rowspan")
            # Células mescladas não existem no Markdown: completa com vazias.
            row.extend([""] * (colspan - 1))
            for dr in range(rowspan):
                for dc in range(colspan):
                    if dr or dc:
                        covered.add((r + dr, col + dc))
            col += colspan
        while (r, col) in covered:
            row.append("")
            col += 1
        grid.append(row)
    columns = max((len(row) for row in grid), default=0)
    if not columns:
        return ""
    for row in grid:
        row.extend([""] * (columns - len(row)))
    return _format_markdown_table(grid, [aligns.get(c) for c in range(columns)])


def extract_tables(body, replacements=None):
    """Troca as tabelas do HTML por marcadores e as converte em Markdown.

    Retorna ``(html, tabelas)``: o HTML com cada tabela substituída por um
    parágrafo-marcador e o dicionário marcador -> tabela Markdown. Os
    marcadores atravessam o markdownify intactos e depois são substituídos.
    ``replacements``: marcadores no texto das células trocados antes de medir
    as colunas (ex.: referências de notas de rodapé).
    """
    if "<table" not in body.lower():
        return body, {}
    soup = BeautifulSoup(body, "html.parser")
    br_token = "brmarkbr" + uuid.uuid4().hex
    tables = {}
    for table in soup.find_all("table"):
        if table.find_parent("table") is not None:
            continue
        token = "brmarktable" + uuid.uuid4().hex
        tables[token] = _table_to_markdown(table, br_token, replacements)
        placeholder = soup.new_tag("p")
        placeholder.string = token
        table.replace_with(placeholder)
    return str(soup), tables


def markdown_table_skeleton(rows, columns):
    """Tabela Markdown vazia (a primeira linha é o cabeçalho)."""
    empty = "| " + " | ".join(["   "] * columns) + " |"
    rule = "| " + " | ".join(["---"] * columns) + " |"
    return "\n".join([empty, rule] + [empty] * (rows - 1))


def _strip_html_tags(text):
    """Remove tags HTML escritas como texto (as de bloco viram espaço)."""

    def replace(match):
        name = (match.group(1) or "").lower()
        return " " if name in _HTML_BREAK_TAGS else ""

    return _HTML_TAG_RE.sub(replace, text)


# Caracteres especiais do Qt: objeto embutido (ex.: imagem) e quebra de linha.
_OBJECT_CHAR = chr(0xFFFC)
_LINE_SEPARATOR_CHAR = chr(0x2028)
_PARAGRAPH_SEPARATOR_CHAR = chr(0x2029)
# Ajuste de tamanho que o próprio Qt aplica a <h1>..<h3> (h4..h6: normal).
_HEADING_SIZE_ADJUSTMENT = {1: 3, 2: 2, 3: 1}
# Espaço máximo antes/depois de um parágrafo colado (não vai para o Markdown).
_MAX_PARAGRAPH_SPACING = 24.0
# Propriedades visuais de caractere (cor, fonte, tamanho, link...).
_VISUAL_CHAR_PROPERTIES = [
    getattr(QTextFormat.Property, name)
    for name in (
        "ForegroundBrush", "BackgroundBrush", "FontFamilies", "FontStyleName",
        "FontPointSize", "FontPixelSize", "FontSizeAdjustment", "FontWeight",
        "FontItalic", "FontUnderline", "TextUnderlineStyle", "TextUnderlineColor",
        "FontOverline", "FontStrikeOut", "FontCapitalization", "FontLetterSpacing",
        "FontWordSpacing", "FontStretch", "TextVerticalAlignment", "TextOutline",
        "IsAnchor", "AnchorHref", "AnchorName", "TextToolTip",
    )
    if hasattr(QTextFormat.Property, name)
]


def _utf16_len(text):
    """Comprimento em unidades UTF-16 (as posições do QTextDocument)."""
    return len(text.encode("utf-16-le")) // 2


def _mime_html(source):
    """HTML do conteúdo colado (ou None), na ordem em que o QTextEdit o lê.

    O atributo ``bgcolor`` é descartado: fundos são removidos de qualquer
    forma e o Qt exporta cores translúcidas (o fundo do cabeçalho das
    tabelas) como ``rgba(...)``, que o próprio leitor de HTML dele não aceita.
    """
    if source.hasFormat("application/x-qrichtext"):
        data = bytes(source.data("application/x-qrichtext")).decode("utf-8", "replace")
        html = '<meta name="qrichtext" content="1" />' + data
    elif source.hasHtml():
        html = source.html()
    else:
        return None
    # O Qt só lê o HTML a partir de <!--StartFragment-->. Ao copiar do próprio
    # editor a partir do início de um título, citação ou bloco de código, ele
    # põe o marcador logo depois da tag de abertura e o formato do primeiro
    # bloco se perderia; o marcador vai para antes da tag.
    html = re.sub(
        r"(?i)(<(?:h[1-6]|pre|blockquote|p)\b[^>]*>)(\s*)<!--StartFragment-->",
        r"<!--StartFragment-->\1\2",
        html,
        count=1,
    )
    return re.sub(r"(?i)\sbgcolor\s*=\s*(\"[^\"]*\"|'[^']*'|[^\s>]+)", "", html)


def _iter_blocks(document):
    block = document.begin()
    while block.isValid():
        yield block
        block = block.next()


def _fragments(block):
    it = block.begin()
    while not it.atEnd():
        fragment = it.fragment()
        if fragment.isValid():
            yield fragment
        it += 1


def _select(cursor, start, end):
    cursor.setPosition(start)
    cursor.setPosition(end, QTextCursor.MoveMode.KeepAnchor)


def _is_quote(block_format):
    """Citação: <blockquote> importado ou a citação do próprio BrMark."""
    level = QTextFormat.Property.BlockQuoteLevel
    if block_format.hasProperty(level) and block_format.intProperty(level) > 0:
        return True
    return (
        block_format.leftMargin() == QUOTE_MARGIN
        and block_format.rightMargin() == QUOTE_MARGIN
    )


def _clean_block_format(old, in_list):
    """Parágrafo só com título, lista/tarefa, código, citação e linha horizontal."""
    clean = QTextBlockFormat()
    # Margem ausente vale 0: só é gravada se existir (assim um parágrafo que
    # já está limpo não é reescrito, o que refaria o layout dele).
    if old.hasProperty(QTextFormat.Property.BlockTopMargin):
        clean.setTopMargin(min(max(old.topMargin(), 0.0), _MAX_PARAGRAPH_SPACING))
    if old.hasProperty(QTextFormat.Property.BlockBottomMargin):
        clean.setBottomMargin(min(max(old.bottomMargin(), 0.0), _MAX_PARAGRAPH_SPACING))
    if old.headingLevel():
        clean.setHeadingLevel(old.headingLevel())
    if in_list:
        clean.setObjectIndex(old.objectIndex())
        if old.marker() != QTextBlockFormat.MarkerType.NoMarker:
            clean.setMarker(old.marker())
    if old.nonBreakableLines():
        clean.setNonBreakableLines(True)
        # Linguagem e identidade do bloco de código (ver apply_code_marks).
        for prop in (CODE_LANGUAGE_PROPERTY, CODE_BLOCK_ID_PROPERTY):
            if old.hasProperty(prop):
                clean.setProperty(prop, old.property(prop))
    # Nota de rodapé e lista de definição (ver apply_block_marks).
    if old.hasProperty(FOOTNOTE_PROPERTY):
        clean.setProperty(FOOTNOTE_PROPERTY, old.property(FOOTNOTE_PROPERTY))
    if old.hasProperty(DEFINITION_PROPERTY):
        clean.setProperty(DEFINITION_PROPERTY, old.property(DEFINITION_PROPERTY))
        if definition_role(old) == "dd":
            clean.setLeftMargin(DEFINITION_INDENT)
    if _is_quote(old):
        clean.setLeftMargin(QUOTE_MARGIN)
        clean.setRightMargin(QUOTE_MARGIN)
    ruler = QTextFormat.Property.BlockTrailingHorizontalRulerWidth
    if old.hasProperty(ruler):
        clean.setProperty(ruler, old.property(ruler))
    return clean


def _clean_char_format(old, heading_level=0, code=False):
    """Caractere só com negrito, itálico e tachado (e o visual de título/código)."""
    clean = QTextCharFormat()
    if heading_level:
        # Títulos: negrito e tamanho padrão do Qt, como os vindos do Markdown.
        if heading_level <= 5:
            clean.setFontWeight(QFont.Weight.Bold)
        adjustment = _HEADING_SIZE_ADJUSTMENT.get(heading_level)
        if adjustment:
            clean.setProperty(QTextFormat.Property.FontSizeAdjustment, adjustment)
    elif old.fontWeight() >= QFont.Weight.DemiBold:
        clean.setFontWeight(QFont.Weight.Bold)
    if old.fontItalic():
        clean.setFontItalic(True)
    if old.fontStrikeOut():
        clean.setFontStrikeOut(True)
    if code:
        clean.setFontFamilies(["monospace"])
    if is_highlight(old) and not code:
        clean.merge(highlight_format())
    return clean


# ---------------------------------------------------------------------- #
# Imagens
# ---------------------------------------------------------------------- #
def image_format(name, alt=""):
    """Imagem do editor: cabe na largura da janela (o Markdown não guarda tamanho)."""
    fmt = QTextImageFormat()
    fmt.setName(name)
    fmt.setMaximumWidth(QTextLength(QTextLength.Type.PercentageLength, 100))
    if alt:
        fmt.setProperty(QTextFormat.Property.ImageAltText, alt)
    return fmt


def _clean_image_format(old):
    """Imagem sem largura/altura fixas (o Markdown não as guarda), cabendo na janela."""
    fmt = QTextImageFormat(old.toImageFormat())
    fmt.clearProperty(QTextFormat.Property.ImageWidth)
    fmt.clearProperty(QTextFormat.Property.ImageHeight)
    fmt.setMaximumWidth(QTextLength(QTextLength.Type.PercentageLength, 100))
    return fmt


def is_image_file(path):
    """True se o caminho é um arquivo de imagem que o Qt sabe ler."""
    extension = os.path.splitext(path)[1].lower().lstrip(".")
    formats = {bytes(f).decode().lower() for f in QImageReader.supportedImageFormats()}
    return bool(extension) and extension in formats and os.path.isfile(path)


def _local_image_path(name, base_dir):
    """Arquivo de uma imagem com caminho relativo à pasta do documento, ou None."""
    url = QUrl(name)
    if not name or name.startswith("/") or not url.isRelative():
        return None
    path = os.path.normpath(os.path.join(base_dir or os.getcwd(), url.path()))
    return path if os.path.isfile(path) else None


def _safe_file_name(name):
    """Nome de arquivo sem espaços nem símbolos (um espaço quebraria o ![](...))."""
    base, extension = os.path.splitext(os.path.basename(name))
    base = re.sub(r"[^\w.-]+", "-", base).strip("-") or translate("BrMark", "image")
    return base + extension.lower()


def _unique_path(directory, name):
    base, extension = os.path.splitext(name)
    candidate, number = os.path.join(directory, name), 2
    while os.path.exists(candidate):
        candidate = os.path.join(directory, f"{base}-{number}{extension}")
        number += 1
    return candidate


def _is_inside(path, directory):
    path = os.path.normpath(os.path.abspath(path))
    directory = os.path.normpath(os.path.abspath(directory))
    return os.path.commonpath([path, directory]) == directory


def sanitize_pasted_document(document, base_dir=None):
    """Limpa (no lugar) o documento colado fora das tabelas.

    Fica só o que o BrMark formata e salva em Markdown: negrito, itálico,
    tachado, títulos, listas (inclusive de tarefas), citação, bloco de código,
    linha horizontal, tabelas, links e imagens da pasta do documento. Cores,
    fontes, tamanhos, fundo, sublinhado, sobrescrito, alinhamento, recuos e
    imagens da web saem;
    tags HTML escritas como texto também (menos dentro de blocos de código).
    Nas células das tabelas coladas vale a regra das células: uma linha só.
    """
    cursor = QTextCursor(document)

    # 1) Tabelas aninhadas (não existem no Markdown) viram texto.
    for table in reversed(list(iter_tables(document))):
        if outermost_table(table) is not table:
            _select(cursor, table.firstPosition() - 1, table.lastPosition() + 1)
            text = " ".join(cursor.selection().toPlainText().split())
            if text:
                cursor.insertText(text)
            else:
                cursor.removeSelectedText()

    # 2) Imagens: ficam só as que são arquivos da pasta do documento (copiar
    #    e colar dentro do próprio BrMark); as da web e outros objetos saem.
    objects = []
    for block in _iter_blocks(document):
        for fragment in _fragments(block):
            fmt = fragment.charFormat()
            if fmt.isImageFormat():
                name = fmt.toImageFormat().name()
                remove = not name.startswith(FORMULA_URL_PREFIX) and _local_image_path(name, base_dir) is None
            else:
                remove = set(fragment.text()) == {_OBJECT_CHAR}
            if remove:
                objects.append((fragment.position(), fragment.position() + fragment.length()))
    for start, end in reversed(objects):
        _select(cursor, start, end)
        cursor.removeSelectedText()

    # 3) Tags HTML escritas como texto saem (menos em blocos de código).
    for block in reversed(list(_iter_blocks(document))):
        if block.blockFormat().nonBreakableLines():
            continue
        text = block.text()
        for match in reversed(list(_HTML_TAG_RE.finditer(text))):
            start = block.position() + _utf16_len(text[: match.start()])
            end = block.position() + _utf16_len(text[: match.end()])
            _select(cursor, start, end)
            if (match.group(1) or "").lower() in _HTML_BREAK_TAGS:
                cursor.insertText(" ")
            else:
                cursor.removeSelectedText()

    # 4) Células: uma linha só (parágrafos e quebras de linha viram espaço).
    _join_cell_lines(document, cursor)

    # 5) Espaços que sobraram das remoções: sem duplos; nas pontas, só nos
    #    parágrafos internos (o 1º e o último se juntam ao texto em volta,
    #    e um espaço ali pode ser intencional).
    blocks = list(_iter_blocks(document))
    for block in reversed(blocks):
        if block.blockFormat().nonBreakableLines():
            continue
        inner = block != blocks[0] and block != blocks[-1]
        text = block.text()
        for match in reversed(list(re.finditer(r"^ +| +$| {2,}", text))):
            at_edge = match.start() == 0 or match.end() == len(text)
            if at_edge and not inner and match.end() - match.start() == 1:
                continue
            start = block.position() + _utf16_len(text[: match.start()])
            end = block.position() + _utf16_len(text[: match.end()])
            _select(cursor, start, end)
            if at_edge and inner:
                cursor.removeSelectedText()
            else:
                cursor.insertText(" ")

    # 6) Formatos: só o que o Markdown guarda.
    _clean_formats(document, cursor)


def _join_cell_lines(document, cursor):
    """Deixa cada célula de tabela com uma linha só."""
    for table in iter_tables(document):
        for row in range(table.rows()):
            for col in range(table.columns()):
                cell = table.cellAt(row, col)
                if not _is_cell_origin(cell, row, col):
                    continue
                for _ in range(document.blockCount()):
                    first = cell.firstCursorPosition().block()
                    if first == cell.lastCursorPosition().block():
                        break
                    _select(cursor, first.position() + first.length() - 1, first.next().position())
                    cursor.insertText(" ")
                first = cell.firstCursorPosition().block()
                text = first.text()
                for index in reversed(
                    [i for i, char in enumerate(text) if char == _LINE_SEPARATOR_CHAR]
                ):
                    start = first.position() + _utf16_len(text[:index])
                    _select(cursor, start, start + 1)
                    cursor.insertText(" ")


# Propriedades de link (âncora + o visual que o próprio Qt aplica a <a>).
_LINK_PROPERTIES = [
    getattr(QTextFormat.Property, name)
    for name in (
        "IsAnchor", "AnchorHref", "AnchorName", "ForegroundBrush",
        "FontUnderline", "TextUnderlineStyle",
    )
    if hasattr(QTextFormat.Property, name)
]


def link_format(href):
    """Formato de link: âncora + endereço, com a cor de link do tema e sublinhado."""
    fmt = QTextCharFormat()
    fmt.setAnchor(True)
    fmt.setAnchorHref(href)
    fmt.setForeground(QApplication.palette().color(QPalette.ColorRole.Link))
    fmt.setFontUnderline(True)
    return fmt


def without_link(fmt):
    """Cópia do formato sem as propriedades de link (âncora, cor, sublinhado)."""
    plain = QTextCharFormat(fmt)
    for prop in _LINK_PROPERTIES:
        plain.clearProperty(prop)
    return plain


def normalize_href(href):
    """Endereço digitado -> endereço do link.

    "www.exemplo.com" ganha "https://"; "nome@exemplo.com" vira "mailto:".
    Caminhos relativos (outro.md, img/foto.png) e âncoras (#secao) ficam como
    estão. Espaços viram %20 (um espaço quebraria o link no Markdown).
    """
    href = href.strip()
    if re.match(r"(?i)^www\.", href):
        href = "https://" + href
    elif re.match(r"^[^\s/:@]+@[^\s/:@]+\.[^\s/:@]+$", href):
        href = "mailto:" + href
    return href.replace(" ", "%20")


def _markdown_safe_url(url):
    """Endereço seguro para [texto](endereço): sem espaços nem ")" solto."""
    url = url.strip().replace(" ", "%20")
    depth = 0
    for char in url:
        depth += {"(": 1, ")": -1}.get(char, 0)
        if depth < 0:
            break
    if depth != 0:
        url = url.replace("(", "%28").replace(")", "%29")
    return url


def _keep_markdown_extras(old, clean):
    """Ao carregar Markdown: mantém links e código inline (`assim`).

    São formatações do Markdown que o editor não cria, mas que vêm dos
    arquivos e precisam continuar visíveis.
    """
    if old.isAnchor():
        for prop in _LINK_PROPERTIES:
            if not old.hasProperty(prop):
                continue
            if prop == QTextFormat.Property.AnchorName:
                # Lista de nomes (ex.: as notas de rodapé): o setProperty
                # genérico do PyQt não aceita a lista (o programa fechava).
                clean.setAnchorNames(old.anchorNames())
            else:
                clean.setProperty(prop, old.property(prop))
        if old.anchorHref().startswith(FOOTNOTE_HREF_PREFIX):
            clean.setVerticalAlignment(QTextCharFormat.VerticalAlignment.AlignSuperScript)
    families = old.fontFamilies() if old.hasProperty(QTextFormat.Property.FontFamilies) else None
    if families and any("mono" in family.lower() for family in families):
        clean.setFontFamilies(families)


def _same_format(a, b):
    """Compara formatos pelas propriedades (o == do Qt depende da ordem)."""
    return a.properties() == b.properties()


def _clean_formats(document, cursor, loaded=False):
    """Deixa nos parágrafos e caracteres só o que o Markdown guarda.

    O formato de caractere do bloco parte do original (preserva os dados
    internos de células e tabelas), apenas sem as propriedades visuais.
    ``loaded``: documento vindo do próprio Markdown (abrir arquivo ou voltar
    da aba Markdown); aí links, imagens, código inline e o alinhamento das
    colunas das tabelas, que o Markdown guarda, são mantidos.
    """
    changes = []
    for block in _iter_blocks(document):
        old = block.blockFormat()
        if QTextCursor(block).currentTable() is not None:
            block_fmt, heading, code = QTextBlockFormat(), 0, False
            align = _horizontal_alignment(old.alignment())
            if loaded and align != Qt.AlignmentFlag.AlignLeft:
                block_fmt.setAlignment(align)  # :---: / ---: da coluna
        else:
            block_fmt = _clean_block_format(old, block.textList() is not None)
            heading, code = old.headingLevel(), old.nonBreakableLines()
        block_char = QTextCharFormat(block.charFormat())
        for prop in _VISUAL_CHAR_PROPERTIES:
            block_char.clearProperty(prop)
        block_char.merge(_clean_char_format(QTextCharFormat(), heading, code))
        runs = []
        for fragment in _fragments(block):
            fmt = fragment.charFormat()
            if fmt.isImageFormat():
                clean = _clean_image_format(fmt)
                if not _same_format(clean, fmt):
                    runs.append((fragment.position(), fragment.length(), clean))
                continue
            clean = _clean_char_format(fmt, heading, code)
            if loaded:
                _keep_markdown_extras(fmt, clean)
            elif fmt.isAnchor() and fmt.anchorHref():
                # Links colados ficam, com o visual padrão de link do tema
                # (a referência de nota de rodapé continua sobrescrita).
                href = fmt.anchorHref()
                if href.startswith(FOOTNOTE_HREF_PREFIX):
                    clean.merge(footnote_reference_format(href[len(FOOTNOTE_HREF_PREFIX):]))
                else:
                    clean.merge(link_format(href))
            if not _same_format(clean, fmt):
                runs.append((fragment.position(), fragment.length(), clean))
        changes.append((block.position(), old, block_fmt, block.charFormat(), block_char, runs))
    # Só grava o que mudou (abrir arquivos grandes continua rápido).
    for position, old_fmt, block_fmt, old_char, block_char, runs in changes:
        cursor.setPosition(position)
        if not _same_format(block_fmt, old_fmt):
            cursor.setBlockFormat(block_fmt)
        if not _same_format(block_char, old_char):
            cursor.setBlockCharFormat(block_char)
        for start, length, fmt in runs:
            _select(cursor, start, start + length)
            cursor.setCharFormat(fmt)


def clean_loaded_document(document):
    """Limpa o documento vindo do Markdown (HTML embutido no arquivo).

    Um arquivo .md pode ter HTML com cores, sublinhado, tamanhos, fundo,
    sobrescrito, centralização ou recuos. Nada disso é Markdown nem é salvo,
    então também não aparece na aba Visual; links, imagens, código inline e
    tudo o que o Markdown guarda continuam.
    """
    _clean_formats(document, QTextCursor(document), loaded=True)


def _plain_first_block(document):
    """Tira o visual de título/código (tamanho e fonte) do primeiro bloco.

    Usado quando o primeiro bloco colado vai se juntar a um parágrafo que já
    tem texto: ali ele não é título nem código, só texto (negrito, itálico e
    tachado continuam).
    """
    cursor = QTextCursor(document)
    for fragment in list(_fragments(document.begin())):
        fmt = fragment.charFormat()
        fmt.clearProperty(QTextFormat.Property.FontSizeAdjustment)
        fmt.clearProperty(QTextFormat.Property.FontFamilies)
        _select(cursor, fragment.position(), fragment.position() + fragment.length())
        cursor.setCharFormat(fmt)


def clean_cell_runs(source):
    """Trechos (texto, negrito, itálico, tachado, link) para colar numa célula.

    Uma célula de tabela Markdown só comporta texto numa linha, com negrito,
    itálico, tachado e links. Do conteúdo colado são descartados: cores,
    fontes, tamanhos, fundo, sublinhado, imagens, títulos e listas (o texto
    fica), quebras de linha e tags HTML escritas como texto.
    """
    runs = []
    html = _mime_html(source)
    if html is not None:
        # O próprio Qt interpreta o HTML (CSS, <b>, <strong>, font-weight...).
        document = QTextDocument()
        document.setHtml(html)
        block = document.begin()
        while block.isValid():
            it = block.begin()
            while not it.atEnd():
                fragment = it.fragment()
                fmt = fragment.charFormat()
                if fragment.isValid() and not fmt.isImageFormat():
                    runs.append((
                        _strip_html_tags(fragment.text()),
                        fmt.fontWeight() >= QFont.Weight.DemiBold,
                        fmt.fontItalic(),
                        fmt.fontStrikeOut(),
                        fmt.anchorHref() if fmt.isAnchor() else "",
                    ))
                it += 1
            runs.append((" ", False, False, False, ""))  # fim do parágrafo
            block = block.next()
    else:
        text = source.text()
        if _HTML_TAG_RE.search(text):
            # Parece código HTML: tira as tags e decodifica entidades (&amp;).
            text = unescape_html(_strip_html_tags(text))
        runs.append((text, False, False, False, ""))

    # Uma linha só: quebras (inclusive U+2028/U+2029) e espaços repetidos
    # viram um espaço; objetos embutidos (U+FFFC, ex.: imagens) somem. O
    # espaço entre trechos fica sem formatação (não entra no link).
    cleaned, pending_space = [], False
    for text, bold, italic, strike, href in runs:
        text = text.replace(_OBJECT_CHAR, " ")
        words = text.split()
        if not words:
            pending_space = pending_space or bool(text)
            continue
        if cleaned and (pending_space or text[0].isspace()):
            cleaned.append((" ", False, False, False, ""))
        cleaned.append((" ".join(words), bold, italic, strike, href))
        pending_space = text[-1].isspace()
    return cleaned


# ---------------------------------------------------------------------- #
# Exportação (HTML e PDF)
# ---------------------------------------------------------------------- #
# Estilo da página HTML exportada: parecido com a aba Visual, legível em tema
# claro ou escuro (segue o tema do navegador) e pronto para imprimir.
EXPORT_CSS = """\
:root { color-scheme: light dark; }
body {
  margin: 0; color: #1f2328; background: #ffffff; line-height: 1.6;
  font-family: system-ui, "Noto Sans", "Segoe UI", Roboto, Ubuntu, Cantarell, sans-serif;
}
main { max-width: 820px; margin: 0 auto; padding: 2rem 1.5rem 4rem; }
h1, h2, h3, h4, h5, h6 { line-height: 1.25; margin: 1.6em 0 .6em; }
h1 { font-size: 2em; } h2 { font-size: 1.5em; } h3 { font-size: 1.25em; }
p, ul, ol, blockquote, pre, table { margin: 0 0 1em; }
a { color: #0b66c3; }
blockquote { margin-left: 0; padding: .1em 1em; border-left: 4px solid #8c8c8c; color: #555; }
code, pre { font-family: ui-monospace, Hack, "Fira Code", "DejaVu Sans Mono", monospace; font-size: .92em; }
code { padding: .1em .3em; background: rgba(128, 128, 128, .15); border-radius: 4px; }
pre { padding: .8em 1em; background: rgba(128, 128, 128, .12); border-radius: 6px; overflow-x: auto; }
pre code { padding: 0; background: none; }
table { border-collapse: collapse; width: 100%; }
th, td { border: 1px solid #888888; padding: 5px 8px; text-align: left; vertical-align: top; }
th { background: rgba(128, 128, 128, .22); }
li.task { list-style: none; }
li.task input { margin: 0 .45em 0 -1.5em; }
hr { border: none; border-top: 1px solid #888888; margin: 2em 0; }
img { max-width: 100%; }
.math-display { text-align: center; margin: 1em 0; overflow-x: auto; }
mark { background: #ffe76a; color: #1f2328; padding: 0 .1em; border-radius: 2px; }
@media (prefers-color-scheme: dark) {
  body { color: #e6e6e6; background: #141618; }
  a { color: #4aa8ff; }
  blockquote { color: #b0b0b0; }
}
@media print {
  body { background: #ffffff; color: #000000; }
  main { max-width: none; padding: 0; }
}
"""


def _rebase_relative_urls(body, source_dir, target_dir):
    """Ajusta links e imagens relativos para a pasta onde o HTML será salvo."""
    if not source_dir or os.path.normpath(source_dir) == os.path.normpath(target_dir):
        return body
    soup = BeautifulSoup(body, "html.parser")
    for tag, attr in (("a", "href"), ("img", "src")):
        for element in soup.find_all(tag):
            value = element.get(attr) or ""
            url = QUrl(value)
            if not value or value.startswith(("#", "/")) or not url.isRelative():
                continue
            target = os.path.normpath(os.path.join(source_dir, url.path()))
            new = os.path.relpath(target, target_dir).replace(os.sep, "/")
            if url.hasFragment():
                new += "#" + url.fragment()
            element[attr] = new
    return str(soup)


def markdown_to_export_html(markdown_text, title, source_dir=None, target_dir=None):
    """Página HTML completa (com estilo) a partir do Markdown do documento."""
    body = new_markdown(highlight=True, export=True).convert(markdown_text)
    # Tarefas: caixas de seleção clicáveis no navegador (a marcação feita na
    # página não volta para o arquivo).
    body = _TASK_UNCHECKED_RE.sub(r'<li class="task">\1<input type="checkbox"> ', body)
    body = _TASK_CHECKED_RE.sub(r'<li class="task">\1<input type="checkbox" checked> ', body)
    if target_dir:
        body = _rebase_relative_urls(body, source_dir, target_dir)
    return (
        "<!DOCTYPE html>\n"
        f'<html lang="{current_language().replace("_", "-")}">\n<head>\n<meta charset="utf-8">\n'
        '<meta name="viewport" content="width=device-width, initial-scale=1">\n'
        f'<meta name="generator" content="{APP_NAME} {APP_VERSION}">\n'
        f"<title>{escape_html(title)}</title>\n"
        f"<style>\n{EXPORT_CSS}{code_highlight_css()}</style>\n</head>\n<body>\n<main>\n"
        f"{body}\n</main>\n</body>\n</html>\n"
    )


def export_pdf(document, path, title):
    """PDF (A4) com o conteúdo da aba Visual, como ele aparece no editor.

    O documento é diagramado na largura útil da página em pixels de tela e
    desenhado em escala no PDF: recuos, espaços e tabelas ficam proporcionais
    ao que se vê no editor (a impressão padrão do Qt encolhe as medidas em
    pixels). As páginas são numeradas no rodapé.
    """
    writer = QPdfWriter(path)
    writer.setPageSize(QPageSize(QPageSize.PageSizeId.A4))
    writer.setPageMargins(QMarginsF(20, 20, 20, 20), QPageLayout.Unit.Millimeter)
    writer.setTitle(title)
    writer.setCreator(f"{APP_NAME} {APP_VERSION}")

    scale = writer.resolution() / 96.0  # pixels do PDF por pixel de tela
    area = writer.pageLayout().paintRectPixels(writer.resolution())
    width = area.width() / scale
    footer = 28.0
    height = area.height() / scale - footer

    copy = document.clone()
    copy.setBaseUrl(document.baseUrl())  # imagens com caminho relativo
    # Fórmulas: em preto e em alta resolução (nítidas na impressão).
    formulas = set(formula_names(copy))
    for name in formulas:
        tex, display = formula_from_url(name)
        pixel_size, x_height = formula_metrics(copy.defaultFont(), display)
        copy.addResource(
            QTextDocument.ResourceType.ImageResource.value, QUrl(name),
            render_formula(tex, display, QColor(Qt.GlobalColor.black), pixel_size, 4.0, x_height),
        )
    if formulas:
        copy.markContentsDirty(0, copy.characterCount())
    copy.setDocumentMargin(0)
    copy.setPageSize(QSizeF(width, height))
    # Blocos de código: cores para papel branco e o mesmo fundo do editor.
    highlighter = CodeBlockHighlighter(copy, paper=True)
    highlighter.rehighlight()
    code_rects = code_block_rects(copy, copy.begin(), math.inf, width, page_height=height)
    code_fill, code_border = code_background_colors(QColor(Qt.GlobalColor.white), QColor(Qt.GlobalColor.black))

    # Texto preto (o tema do editor pode ser escuro); links e o resto mantêm
    # as próprias cores.
    palette = QPalette(QApplication.palette())
    palette.setColor(QPalette.ColorRole.Text, QColor(Qt.GlobalColor.black))
    number_font = QFont(copy.defaultFont())
    number_font.setPointSizeF(max(number_font.pointSizeF() - 1, 6))

    painter = QPainter(writer)
    try:
        for page in range(copy.pageCount()):
            if page:
                writer.newPage()
            painter.save()
            painter.scale(scale, scale)
            top = page * height
            painter.translate(0, -top)
            context = QAbstractTextDocumentLayout.PaintContext()
            context.clip = QRectF(0, top, width, height)
            context.palette = palette
            # O fundo dos blocos de código passa 4 px das laterais do texto.
            painter.setClipRect(context.clip.adjusted(-8, 0, 8, 0))
            paint_code_backgrounds(painter, code_rects, code_fill, code_border)
            painter.setClipRect(context.clip)
            copy.documentLayout().draw(painter, context)
            painter.restore()

            # Número da página, em coordenadas do próprio PDF (sem a escala:
            # o tamanho em pontos da fonte já é calculado na resolução dele).
            painter.save()
            painter.setPen(QColor(Qt.GlobalColor.black))
            painter.setFont(number_font)
            painter.drawText(
                QRectF(0, height * scale, width * scale, footer * scale),
                int(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignBottom),
                str(page + 1),
            )
            painter.restore()
    finally:
        painter.end()


# ---------------------------------------------------------------------- #
# Tabelas: documento do editor visual (QTextTable)
# ---------------------------------------------------------------------- #
def iter_tables(document, nested=True):
    """Percorre as tabelas do documento (ou só as de nível superior)."""
    frames = list(document.rootFrame().childFrames())
    while frames:
        frame = frames.pop(0)
        is_table = isinstance(frame, QTextTable)
        if is_table:
            yield frame
        if nested or not is_table:
            frames.extend(frame.childFrames())


def outermost_table(table):
    outer, frame = table, table.parentFrame()
    while frame is not None:
        if isinstance(frame, QTextTable):
            outer = frame
        frame = frame.parentFrame()
    return outer


def _flag_value(flag):
    return flag.value if hasattr(flag, "value") else int(flag)


def _horizontal_alignment(alignment):
    value = _flag_value(alignment)
    for flag in (
        Qt.AlignmentFlag.AlignHCenter,
        Qt.AlignmentFlag.AlignRight,
        Qt.AlignmentFlag.AlignJustify,
    ):
        if value & _flag_value(flag):
            return flag
    return Qt.AlignmentFlag.AlignLeft


def _is_cell_origin(cell, row, column):
    """True se (row, column) é onde a célula começa (não coberta por mescla)."""
    return cell.row() == row and cell.column() == column


def _cell_blocks(cell):
    block = cell.firstCursorPosition().block()
    last = cell.lastCursorPosition().block()
    while block.isValid():
        yield block
        if block == last:
            break
        block = block.next()


def _cell_cursor(cell):
    cursor = cell.firstCursorPosition()
    cursor.setPosition(cell.lastCursorPosition().position(), QTextCursor.MoveMode.KeepAnchor)
    return cursor


def style_table(table):
    """Aplica a aparência padrão do BrMark a uma tabela do editor visual.

    Bordas finas, largura total e a primeira linha destacada como cabeçalho
    (fundo e negrito), que é como o Markdown a interpreta. O alinhamento de
    cada coluna segue o da célula de cabeçalho, que é o que o Markdown guarda.
    """
    border_brush = QBrush(TABLE_BORDER_COLOR)
    solid = QTextFrameFormat.BorderStyle.BorderStyle_Solid
    fmt = table.format()
    fmt.setBorder(TABLE_BORDER_WIDTH)
    fmt.setBorderStyle(solid)
    fmt.setBorderBrush(border_brush)
    fmt.setBorderCollapse(True)
    fmt.setCellSpacing(0)
    fmt.setCellPadding(TABLE_CELL_PADDING)
    fmt.setTopMargin(TABLE_MARGIN)
    fmt.setBottomMargin(TABLE_MARGIN)
    fmt.setLeftMargin(0)
    fmt.setRightMargin(0)
    fmt.setWidth(QTextLength(QTextLength.Type.PercentageLength, 100))
    fmt.clearProperty(QTextFormat.Property.TableColumnWidthConstraints)
    fmt.setHeaderRowCount(1)
    fmt.setAlignment(Qt.AlignmentFlag.AlignLeft)
    if fmt != table.format():
        table.setFormat(fmt)

    header_brush = QBrush(TABLE_HEADER_BACKGROUND)
    bold = QTextCharFormat()
    bold.setFontWeight(QFont.Weight.Bold)
    for row in range(table.rows()):
        for col in range(table.columns()):
            cell = table.cellAt(row, col)
            if not _is_cell_origin(cell, row, col):
                continue
            current = cell.format().toTableCellFormat()
            cell_fmt = QTextTableCellFormat(current)
            # A grade precisa estar em cada célula: com bordas colapsadas, o
            # Qt 6.8 (Debian 13) não desenha a grade definida só na tabela.
            cell_fmt.setBorder(TABLE_BORDER_WIDTH)
            cell_fmt.setBorderBrush(border_brush)
            cell_fmt.setBorderStyle(solid)
            if row == 0:
                cell_fmt.setBackground(header_brush)
            else:
                cell_fmt.clearBackground()
            if cell_fmt != current:
                cell.setFormat(cell_fmt)
            if row == 0:
                cursor = _cell_cursor(cell)
                cursor.mergeCharFormat(bold)
                cursor.mergeBlockCharFormat(bold)

    for col in range(table.columns()):
        header = table.cellAt(0, col)
        align = _horizontal_alignment(header.firstCursorPosition().blockFormat().alignment())
        for row in range(1, table.rows()):
            cell = table.cellAt(row, col)
            if not _is_cell_origin(cell, row, col):
                continue
            for block in _cell_blocks(cell):
                if _horizontal_alignment(block.blockFormat().alignment()) != align:
                    block_fmt = QTextBlockFormat()
                    block_fmt.setAlignment(align)
                    QTextCursor(block).mergeBlockFormat(block_fmt)


def remove_table(table):
    """Remove a tabela inteira do documento."""
    cursor = QTextCursor(table.document())
    cursor.setPosition(table.firstPosition() - 1)
    cursor.setPosition(table.lastPosition() + 1, QTextCursor.MoveMode.KeepAnchor)
    cursor.removeSelectedText()


def _split_edges(start, end, lows, highs):
    """Bordas entre faixas (linhas ou colunas) a partir das extensões medidas."""
    count = len(lows)
    edges = [start]
    for i in range(count - 1):
        a, b = highs[i], lows[i + 1]
        if math.isinf(a) or math.isinf(b):
            edges.append(start + (end - start) * (i + 1) / count)
        else:
            edges.append((a + b) / 2)
    edges.append(end)
    return edges


def _band_index(edges, value):
    """Índice da faixa (entre bordas consecutivas) que contém ``value``."""
    index = bisect.bisect_right(edges, value) - 1
    return min(max(index, 0), len(edges) - 2)


# ---------------------------------------------------------------------- #
# Formatação automática: Markdown digitado na aba Visual vira formatação
# ---------------------------------------------------------------------- #
# Regras de bloco: a marca é todo o texto antes do cursor, no início do
# parágrafo, e o gatilho é o espaço.
_AUTO_BLOCK_RULES = [
    (re.compile(r"^(#{1,6}) $"), "heading"),
    (re.compile(r"^[-*+] $"), "bullet"),
    (re.compile(r"^(\d{1,9})[.)] $"), "numbered"),
    (re.compile(r"^\[([ xX])\] $"), "task"),
    (re.compile(r"^> $"), "quote"),
    (re.compile(r"^: $"), "definition"),
]
# Regras de texto: o gatilho é o caractere de fechamento. Para cada um, os
# padrões (testados no texto da linha antes do cursor), o tipo e o tamanho
# da marca de abertura. Como no Markdown, "_" no meio de palavra
# (nome_de_arquivo) não é ênfase; aqui o mesmo vale para "*" (2*3*4).
_AUTO_INLINE_RULES = {
    "*": [
        (re.compile(r"(?<![\w*\\])\*\*(?![\s*])(.+?)(?<![\s*\\])\*\*$"), "bold", 2),
        (re.compile(r"(?<![\w*\\])\*(?![\s*])([^*]+?)(?<![\s\\])\*$"), "italic", 1),
    ],
    "_": [
        (re.compile(r"(?<![\w\\])__(?![\s_])(.+?)(?<![\s_\\])__$"), "bold", 2),
        (re.compile(r"(?<![\w\\])_(?![\s_])([^_]+?)(?<![\s\\])_$"), "italic", 1),
    ],
    "~": [(re.compile(r"(?<![~\\])~~(?![\s~])(.+?)(?<![\s~\\])~~$"), "strike", 2)],
    "=": [(re.compile(r"(?<![=\\])==(?![\s=])(.+?)(?<![\s=\\])==$"), "mark", 2)],
    "`": [(re.compile(r"(?<![`\\])`([^`]+)`$"), "code", 1)],
    ")": [(re.compile(r"(?<![!\\])\[([^\]]+)\]\(([^()\s]+)\)$"), "link", 1)],
}
# Regras de Enter: a linha inteira é a marca.
_AUTO_CODE_FENCE_RE = re.compile(r"(?:```|~~~)([^`\s]*)")
_AUTO_RULER_RE = re.compile(r"([-*_])(?:\s*\1){2,}")
_AUTO_TABLE_ROW_RE = re.compile(r"\|(.+)\|")


def _inside_open_code(text):
    """True se o texto termina dentro de um `código` ainda não fechado."""
    return len(re.findall(r"(?<!\\)`", text)) % 2 == 1


def _is_inline_code(fmt):
    families = fmt.fontFamilies() if fmt.hasProperty(QTextFormat.Property.FontFamilies) else None
    return bool(families) and any("mono" in family.lower() for family in families)


# ---------------------------------------------------------------------- #
# Realce de sintaxe da aba Markdown (só exibição: o texto não muda)
# ---------------------------------------------------------------------- #
_HL_FENCE_RE = re.compile(r"^\s{0,3}(`{3,}|~{3,})")
_HL_HEADING_RE = re.compile(r"^(#{1,6})(.*?)(#*)\s*$")  # o Python-Markdown nem exige espaço
_HL_RULER_RE = re.compile(r"^\s{0,3}([-*_])(?:\s*\1){2,}\s*$")
_HL_TABLE_RULE_RE = re.compile(r"^\s*\|?(\s*:?-+:?\s*\|)+(\s*:?-+:?\s*)?\|?\s*$")
_HL_QUOTE_RE = re.compile(r"^\s{0,3}((?:>\s?)+)")
_HL_LIST_RE = re.compile(r"(\s*)([-*+]|\d{1,9}[.)])(\s+)(\[[ xX]\](?=\s|$))?")
_HL_ESCAPE_RE = re.compile(r"\\[\\`*_{}\[\]()#+\-.!|~<>]")
_HL_CODE_RE = re.compile(r"(`+)(.+?)(?<!`)\1(?!`)")
_HL_LINK_RE = re.compile(r"(!?\[)([^\]]*)(\]\()([^)\s]*)((?:\s+\"[^\"]*\")?\))")
_HL_AUTOLINK_RE = re.compile(r"<(?:https?|ftp|mailto):[^>\s]+>")
_HL_BOLD_RE = re.compile(r"(\*\*|__)(?=\S)(.+?)(?<=\S)\1")
_HL_STRIKE_RE = re.compile(r"(~~)(?=\S)(.+?)(?<=\S)~~")
_HL_MARK_RE = re.compile(r"(==)(?=[^\s=])(.+?)(?<=[^\s=])==")
_HL_MATH_RE = re.compile(f"(?:{_MATH_DISPLAY_PATTERN})|(?:{_MATH_INLINE_PATTERN})")
_HL_ITALIC_RE = re.compile(
    r"(?<![\w*\\])(\*)(?=[^\s*])(.+?)(?<=[^\s*\\])\*(?!\*)"
    r"|(?<![\w\\])(_)(?=[^\s_])(.+?)(?<=[^\s_\\])_(?!\w)"
)


def _readable(color, background, text, minimum=4.5):
    """A cor, escurecida/clareada na direção do texto até ter contraste."""
    for weight in (1.0, 0.8, 0.6, 0.4, 0.2):
        candidate = _mix(color, text, weight)
        if _contrast_ratio(candidate, background) >= minimum:
            return candidate
    return QColor(text)


class MarkdownHighlighter(QSyntaxHighlighter):
    """Colore o Markdown da aba Markdown, como o Kate ou o Notepad++.

    É só exibição: as marcas continuam visíveis e o texto não muda (o arquivo
    salvo, a cópia e o "desfazer" não têm nenhum rastro das cores). As cores
    vêm do tema; ``update_colors`` + ``rehighlight`` refazem após trocar o
    tema. Blocos de código (```) usam o estado de cada linha do Qt: os dois
    bits de baixo dizem se a linha está numa cerca (``` ou ~~~); os de cima,
    na cerca de abertura, resumem a linguagem e, no código, as cores das
    linhas seguintes (o código é colorido pelo Pygments, como na aba Visual).
    """

    NORMAL, IN_BACKTICKS, IN_TILDES, IN_MATH = 0, 1, 2, 3
    # Marcações por caractere, combinadas num formato no fim.
    HEADING, BOLD, ITALIC, STRIKE, CODE, LINK, MARKER, QUOTE, DIM, CODE_BLOCK, MARK, MATH = (
        1 << i for i in range(12)
    )

    def __init__(self, document):
        super().__init__(document)
        self._formats = {}
        self._fence = None  # cache do código da última cerca lida (_CodeGroup)
        self._too_big = None
        self.update_colors()

    def update_colors(self):
        """Cores derivadas do tema atual (legíveis no claro e no escuro)."""
        palette = QApplication.palette()
        base = palette.color(QPalette.ColorRole.Base)
        text = palette.color(QPalette.ColorRole.Text)
        dark = _relative_luminance(base) < 0.4
        self._accent = _readable(palette.color(QPalette.ColorRole.Highlight), base, text)
        self._link = _readable(palette.color(QPalette.ColorRole.Link), base, text)
        self._code = _readable(QColor("#e5a85a" if dark else "#a8550a"), base, text)
        self._code_background = QColor(128, 128, 128, 38)
        self._dim = _mix(text, base, 0.5)
        self._quote = _mix(text, base, 0.75)
        self._token_formats = code_token_formats(base, text)
        self._math = _readable(QColor("#56b6c2" if dark else "#0b7285"), base, text)
        self._formats.clear()
        self._fence = None

    def _format(self, flags):
        fmt = self._formats.get(flags)
        if fmt is None:
            fmt = QTextCharFormat()
            if flags & self.CODE:  # código inline: cor e fundo leve
                fmt.setForeground(self._code)
                fmt.setBackground(self._code_background)
            if flags & self.CODE_BLOCK:  # bloco ```: só a cor (o fundo por
                fmt.setForeground(self._code)  # caractere ficaria serrilhado)
            if flags & self.QUOTE:
                fmt.setForeground(self._quote)
                fmt.setFontItalic(True)
            if flags & self.HEADING:
                fmt.setForeground(self._accent)
                fmt.setFontWeight(QFont.Weight.Bold)
            if flags & self.LINK:
                fmt.setForeground(self._link)
                fmt.setFontUnderline(True)
            if flags & self.MARKER:
                fmt.setForeground(self._accent)
                fmt.setFontWeight(QFont.Weight.Bold)
            if flags & self.BOLD:
                fmt.setFontWeight(QFont.Weight.Bold)
            if flags & self.ITALIC:
                fmt.setFontItalic(True)
            if flags & self.STRIKE:
                fmt.setFontStrikeOut(True)
            if flags & self.MATH:  # fórmula: o LaTeX não é Markdown
                fmt.setForeground(self._math)
            if flags & self.MARK:  # marca-texto: fundo amarelo translúcido
                fmt.setBackground(QColor(255, 231, 106, 95))
            if flags & self.DIM:
                fmt.setForeground(self._dim)
            self._formats[flags] = fmt
        return fmt

    def highlightBlock(self, text):
        flags = [0] * len(text)

        def mark(start, end, flag):
            for i in range(start, end):
                flags[i] |= flag

        state = self.previousBlockState()
        kind = state & 3 if state > 0 else self.NORMAL
        if kind == self.IN_MATH:
            # Fórmula em bloco de várias linhas ($$ ... $$), até o "$$" ou até
            # o fim do parágrafo.
            mark(0, len(text), self.MATH)
            closing = text.find("$$")
            if closing != -1:
                mark(closing, closing + 2, self.DIM)
            self.setCurrentBlockState(self.IN_MATH if closing == -1 and text.strip() else self.NORMAL)
            self._apply(text, flags)
            return
        opening = text.find("$$")
        if text.lstrip().startswith("$$") and text.find("$$", opening + 2) == -1:
            mark(0, len(text), self.MATH)
            mark(opening, opening + 2, self.DIM)
            self.setCurrentBlockState(self.IN_MATH)
            self._apply(text, flags)
            return
        fence = _HL_FENCE_RE.match(text)
        if kind in (self.IN_BACKTICKS, self.IN_TILDES):
            fence_char = "`" if kind == self.IN_BACKTICKS else "~"
            if fence and fence.group(1)[0] == fence_char and not text[fence.end():].strip():
                mark(0, len(text), self.CODE_BLOCK | self.DIM)  # cerca de fechamento
                self.setCurrentBlockState(self.NORMAL)
                self._apply(text, flags)
            else:
                # Cerca com linguagem conhecida: cores do Pygments sobre a cor
                # normal do texto (como no Kate); sem linguagem, a cor de código.
                block = self.currentBlock()
                group = self._fenced_group(block, text, fence_char)
                summary = 0
                if group is None:
                    mark(0, len(text), self.CODE_BLOCK)
                    self._apply(text, flags)
                else:
                    index = block.blockNumber() - group.first
                    for start, size, category in group.ranges[index]:
                        self.setFormat(start, size, self._token_formats[category])
                    summary = group.states[index]
                self.setCurrentBlockState(kind | (summary << 2))
            return
        if fence:
            mark(0, len(text), self.CODE_BLOCK | self.DIM)  # cerca de abertura (e linguagem)
            language = clean_code_language(text[fence.end():])
            self.setCurrentBlockState(
                (self.IN_BACKTICKS if fence.group(1)[0] == "`" else self.IN_TILDES)
                | ((hash(language) & 0x0FFFFFFF) << 2)
            )
            self._apply(text, flags)
            return
        self.setCurrentBlockState(self.NORMAL)

        # Blocos: título, linha horizontal, separador de tabela, citação, lista.
        heading = _HL_HEADING_RE.match(text)
        if heading:
            mark(0, len(text), self.HEADING)
            mark(0, heading.end(1), self.DIM)
            if heading.group(3):
                mark(heading.start(3), heading.end(3), self.DIM)
        elif _HL_RULER_RE.match(text) or _HL_TABLE_RULE_RE.match(text):
            mark(0, len(text), self.DIM)
            self._apply(text, flags)
            return
        else:
            position = 0
            quote = _HL_QUOTE_RE.match(text)
            if quote:
                mark(quote.start(1), quote.end(1), self.MARKER)
                mark(quote.end(1), len(text), self.QUOTE)
                position = quote.end()
            item = _HL_LIST_RE.match(text, position)
            if item:
                mark(item.start(2), item.end(2), self.MARKER)
                if item.group(4):
                    mark(item.start(4), item.end(4), self.MARKER)

        # Texto: escapes, código, links e tags primeiro (o que está dentro
        # deles não é ênfase); depois negrito, tachado e itálico.
        protected = [False] * len(text)

        def protect(start, end):
            for i in range(start, end):
                protected[i] = True

        def free(*positions):
            return not any(protected[i] for i in positions if 0 <= i < len(text))

        for match in _HL_ESCAPE_RE.finditer(text):
            mark(match.start(), match.start() + 1, self.DIM)
            protect(match.start(), match.end())
        for match in _HL_CODE_RE.finditer(text):
            if free(match.start(), match.end() - 1):
                mark(match.start(), match.end(), self.CODE)
                mark(match.start(1), match.end(1), self.DIM)
                mark(match.end() - len(match.group(1)), match.end(), self.DIM)
                protect(match.start(), match.end())
        for match in _HL_MATH_RE.finditer(text):
            if free(match.start(), match.end() - 1):
                size = 2 if text.startswith("$$", match.start()) else 1
                mark(match.start(), match.end(), self.MATH)
                mark(match.start(), match.start() + size, self.DIM)
                mark(match.end() - size, match.end(), self.DIM)
                protect(match.start(), match.end())
        for match in _HL_LINK_RE.finditer(text):
            if free(match.start(), match.end() - 1):
                mark(match.start(2), match.end(2), self.LINK)
                for group in (1, 3, 4, 5):
                    mark(match.start(group), match.end(group), self.DIM)
                protect(match.start(1), match.end(1))
                protect(match.start(3), match.end())
        for pattern in (_HL_AUTOLINK_RE, _HTML_TAG_RE):
            for match in pattern.finditer(text):
                if free(match.start(), match.end() - 1):
                    mark(match.start(), match.end(), self.LINK if pattern is _HL_AUTOLINK_RE else self.DIM)
                    protect(match.start(), match.end())
        for pattern, flag in ((_HL_BOLD_RE, self.BOLD), (_HL_STRIKE_RE, self.STRIKE), (_HL_MARK_RE, self.MARK)):
            for match in pattern.finditer(text):
                size = len(match.group(1))
                if free(match.start(), match.end() - 1):
                    mark(match.start(), match.end(), flag)
                    mark(match.start(), match.start() + size, self.DIM)
                    mark(match.end() - size, match.end(), self.DIM)
        for match in _HL_ITALIC_RE.finditer(text):
            if free(match.start(), match.end() - 1):
                mark(match.start(), match.end(), self.ITALIC)
                mark(match.start(), match.start() + 1, self.DIM)
                mark(match.end() - 1, match.end(), self.DIM)
        if text.lstrip().startswith("|"):  # linha de tabela: barras apagadas
            for i, char in enumerate(text):
                if char == "|" and not protected[i]:
                    flags[i] |= self.DIM
        self._apply(text, flags)

    def _fenced_group(self, block, text, fence_char):
        """O código da cerca de ``block`` lido pelo Pygments (com cache)."""
        number = block.blockNumber()
        group = self._fence
        if group is not None:
            index = number - group.first
            if 0 <= index < len(group.lines) and group.lines[index] == text:
                opening = self.document().findBlockByNumber(group.first - 1)
                if opening.text() == group.key:
                    return group
        revision = self.document().revision()
        if self._too_big == (revision, number - 1):
            # A linha anterior já era de uma cerca grande demais: esta também.
            self._too_big = (revision, number)
            return None

        def inside(candidate):  # a linha anterior a ``candidate`` está na cerca
            previous = candidate.previous()
            state = previous.userState() if previous.isValid() else -1
            return state > 0 and state & 3 != self.NORMAL

        # Sobe até a 1ª linha de código (as anteriores já foram coloridas e
        # têm o estado em dia); a linha antes dela é a cerca de abertura.
        first, size = block, 1
        while first.previous().isValid() and inside(first.previous()):
            first = first.previous()
            size += 1
            if size > CODE_HIGHLIGHT_MAX_LINES:
                self._too_big = (revision, number)
                return None
        opening = first.previous()
        fence = _HL_FENCE_RE.match(opening.text()) if opening.isValid() else None
        lexer = code_lexer(clean_code_language(opening.text()[fence.end():])) if fence else None
        if lexer is None:
            return None
        lines, current = [], first
        while current.isValid():
            line = current.text()
            closing = _HL_FENCE_RE.match(line)
            if closing and closing.group(1)[0] == fence_char and not line[closing.end():].strip():
                break
            lines.append(line)
            if len(lines) > CODE_HIGHLIGHT_MAX_LINES:
                self._too_big = (revision, number)
                return None
            current = current.next()
        lexed = lex_code_lines(lexer, lines)
        if lexed is None:
            return None
        self._fence = _CodeGroup(first.blockNumber(), lines, opening.text(), *lexed)
        return self._fence

    def _apply(self, text, flags):
        """Aplica as marcações em trechos (posições do Qt são em UTF-16)."""
        offsets = None
        if not text.isascii() and any(ord(char) > 0xFFFF for char in text):
            offsets = [0]
            for char in text:
                offsets.append(offsets[-1] + (2 if ord(char) > 0xFFFF else 1))
        position = 0
        for value, run in itertools.groupby(flags):
            length = sum(1 for _ in run)
            if value:
                if offsets is None:
                    self.setFormat(position, length, self._format(value))
                else:
                    start = offsets[position]
                    self.setFormat(start, offsets[position + length] - start, self._format(value))
            position += length


# ---------------------------------------------------------------------- #
# Blocos de código: linguagem (```python) e realce de sintaxe (Pygments)
# ---------------------------------------------------------------------- #
# Na aba Visual, cada parágrafo de um bloco de código guarda no próprio
# formato a linguagem e a identidade do bloco (assim dois blocos vizinhos
# continuam separados ao salvar). As cores são só exibição
# (QSyntaxHighlighter): não entram no arquivo, na cópia nem no "desfazer".
CODE_LANGUAGE_PROPERTY = QTextFormat.Property.UserProperty + 1
CODE_BLOCK_ID_PROPERTY = QTextFormat.Property.UserProperty + 2
# Acima disso o bloco fica sem cores: o Pygments relê o bloco inteiro a cada
# tecla (1000 linhas levam ~60 ms).
CODE_HIGHLIGHT_MAX_LINES = 1000
CODE_HIGHLIGHT_MAX_CHARS = 200_000
# Sugestões do diálogo "Linguagem do bloco de código" (aceita qualquer nome).
COMMON_CODE_LANGUAGES = [
    "bash", "c", "cpp", "csharp", "css", "diff", "dockerfile", "go", "html", "ini",
    "java", "javascript", "json", "kotlin", "lua", "makefile", "markdown", "perl",
    "php", "powershell", "python", "ruby", "rust", "sql", "swift", "toml",
    "typescript", "xml", "yaml",
]
_code_block_ids = itertools.count(1)
# O que vale depois da cerca ``` (o mesmo que o Python-Markdown aceita).
_CODE_LANGUAGE_RE = re.compile(r"[\w#+-][\w#.+-]*")
_PRE_CODE_RE = re.compile(r"<pre\b[^>]*>(\s*<code\b[^>]*>)?", re.IGNORECASE)
_CODE_CLASS_LANGUAGE_RE = re.compile(r"""class\s*=\s*["'][^"']*?\blanguage-([^\s"']+)""")
_PRE_TAG_RE = re.compile(r"<pre\b[^>]*>")
_PRE_MARK_RE = re.compile(
    r'<pre\b[^>]*?-qt-user-state:\s*(\d+)[^>]*?\bdata-brmark-code="(\d+)"[^>]*?\bdata-brmark-lang="([^"]*)"'
)
_QT_USER_STATE_RE = re.compile(r"\s*-qt-user-state:\s*-?\d+;?")


def clean_code_language(text):
    """Nome da linguagem como vai depois da cerca ``` (ex.: python, c++)."""
    match = _CODE_LANGUAGE_RE.search(text or "")
    return match.group(0) if match else ""


def code_language(block_format):
    return block_format.stringProperty(CODE_LANGUAGE_PROPERTY)


def code_block_id(block_format):
    return block_format.intProperty(CODE_BLOCK_ID_PROPERTY)


def new_code_block_id():
    return next(_code_block_ids)


def _in_code_block(block, code_id):
    return (
        block.isValid()
        and block.blockFormat().nonBreakableLines()
        and code_block_id(block.blockFormat()) == code_id
    )


def code_block_range(block, limit=None):
    """(primeiro, último) parágrafo do bloco de código de ``block``.

    Com ``limit``, devolve None se o bloco tiver mais parágrafos que isso.
    """
    code_id = code_block_id(block.blockFormat())
    first = last = block
    size = 1
    while _in_code_block(first.previous(), code_id):
        first = first.previous()
        size += 1
        if limit is not None and size > limit:
            return None
    while _in_code_block(last.next(), code_id):
        last = last.next()
        size += 1
        if limit is not None and size > limit:
            return None
    return first, last


def mark_code_blocks(html):
    """HTML do Python-Markdown -> cada <pre> marcado para ``apply_code_marks``.

    O leitor de HTML do Qt descarta a classe ``language-xxx``: a linguagem vai
    num atributo lido pelo BrMark, e o número do bloco no estado de parágrafo
    (``-qt-user-state``), que o Qt guarda no 1º parágrafo de cada <pre> (os
    demais parágrafos do <pre> seguem o 1º). A quebra de linha que o
    Python-Markdown deixa antes de </code> viraria uma linha vazia a mais no
    fim do bloco.
    """
    html = re.sub(r"\n(</code>\s*</pre>)", r"\1", html)
    numbers = itertools.count()

    def marked(match):
        found = _CODE_CLASS_LANGUAGE_RE.search(match.group(0))
        language = clean_code_language(found.group(1)) if found else ""
        number = next(numbers)
        return (
            f'<pre style="-qt-user-state:{number}" data-brmark-code="{number}" '
            f'data-brmark-lang="{language}">' + (match.group(1) or "")
        )

    return _PRE_CODE_RE.sub(marked, html)


def apply_code_marks(document, html=""):
    """Depois do setHtml: linguagem e identidade de cada bloco de código.

    Cada <pre> marcado (``mark_code_blocks`` ou a cópia do próprio BrMark)
    traz no estado do seu 1º parágrafo o número da marca, com o bloco e a
    linguagem; os parágrafos seguintes sem marca continuam o bloco anterior.
    Blocos sem marca (colados de outros programas) ganham identidade nova.

    Na cópia, cada linha de código é marcada: o HTML que o próprio Qt
    exporta ("qrichtext") volta sem o formato de código ao ser lido de novo
    (o leitor do Qt ignora o <pre> nesse modo), e a marca o restaura.
    """
    found = {int(n): (int(code), language) for n, code, language in _PRE_MARK_RE.findall(html)}
    ids, marks, code_id, language, previous_code = {}, [], 0, "", False
    for block in _iter_blocks(document):
        state = block.userState()
        if state != -1:
            block.setUserState(-1)  # o estado é do realce de sintaxe
        fmt = block.blockFormat()
        if state in found:
            number, language = found[state]
            if number not in ids:
                ids[number] = new_code_block_id()
            code_id = ids[number]
        elif not fmt.nonBreakableLines():
            previous_code = False
            continue
        elif not previous_code:
            code_id, language = new_code_block_id(), code_language(fmt)
        if previous_code and marks and marks[-1][2] == code_id:
            marks[-1][1] = block.position()  # mesmo bloco: estende a faixa
        else:
            marks.append([block.position(), block.position(), code_id, language])
        previous_code = True
    # Um passo por bloco de código (não por linha): o Qt refaz o layout a
    # cada mudança de formato.
    cursor = QTextCursor(document)
    for first, last, code_id, language in marks:
        _select(cursor, first, last)
        fmt = QTextBlockFormat()
        fmt.setNonBreakableLines(True)
        fmt.setProperty(CODE_BLOCK_ID_PROPERTY, code_id)
        if language:
            fmt.setProperty(CODE_LANGUAGE_PROPERTY, language)
        cursor.mergeBlockFormat(fmt)


def code_block_marks(first_block, last_block=None):
    """(linguagem, nº do bloco) de cada parágrafo de código, em ordem."""
    marks, number, previous = [], -1, None
    block = first_block
    while block.isValid():
        fmt = block.blockFormat()
        if fmt.nonBreakableLines():
            code_id = code_block_id(fmt)
            if previous is None or code_id != previous:
                number += 1
            marks.append((code_language(fmt), number))
            previous = code_id
        else:
            previous = None
        if block == last_block:
            break
        block = block.next()
    return marks


def annotate_code_html(html, marks):
    """Marca cada <pre> do HTML exportado pelo Qt com o bloco e a linguagem.

    O Qt exporta um <pre> por parágrafo de código, na ordem do documento
    (``marks`` vem de ``code_block_marks``). Ao salvar, os atributos dizem
    quais linhas formam cada bloco e a linguagem da cerca; ao copiar, cada
    linha também leva o número da marca no ``-qt-user-state``, lido na
    colagem (``apply_code_marks``). Se a contagem não bater, o HTML fica
    como está.
    """
    tags = list(_PRE_TAG_RE.finditer(html))
    if not marks or len(tags) != len(marks):
        return html
    parts, end = [], 0
    for line, (match, (language, number)) in enumerate(zip(tags, marks)):
        tag = _QT_USER_STATE_RE.sub("", match.group(0))
        if 'style="' in tag:
            tag = tag.replace('style="', f'style="-qt-user-state:{line}; ', 1)
        else:
            tag = tag[:-1] + f' style="-qt-user-state:{line};">'
        tag = tag[:-1] + f' data-brmark-code="{number}" data-brmark-lang="{language}">'
        parts += [html[end:match.start()], tag]
        end = match.end()
    parts.append(html[end:])
    return "".join(parts)


def code_highlighting_available():
    return get_lexer_by_name is not None


@functools.lru_cache(maxsize=128)
def code_lexer(language):
    """Lexer do Pygments para o nome da cerca (ou extensão: yml, rs), ou None.

    "text" (texto simples) não tem cores: conta como sem lexer.
    """
    if not language or not code_highlighting_available():
        return None
    name = language.lower()
    for find in (
        lambda: get_lexer_by_name(name),
        lambda: get_lexer_for_filename("code." + name),
    ):
        try:
            lexer = find()
        except ClassNotFound:
            continue
        return None if "text" in lexer.aliases else lexer
    return None


# Categorias de cor: (tema escuro, tema claro, contraste mínimo com o fundo).
_CODE_CATEGORY_COLORS = {
    "keyword": ("#c678dd", "#a626a4", 4.5),
    "type": ("#e5c07b", "#c18401", 4.5),
    "builtin": ("#56b6c2", "#0184bc", 4.5),
    "function": ("#61afef", "#4078f2", 4.5),
    "string": ("#98c379", "#50a14f", 4.5),
    "escape": ("#56b6c2", "#0184bc", 4.5),
    "constant": ("#d19a66", "#986801", 4.5),
    "comment": ("#7f848e", "#a0a1a7", 3.0),
    "tag": ("#e06c75", "#e45649", 4.5),
    "attribute": ("#d19a66", "#986801", 4.5),
    "variable": ("#e06c75", "#e45649", 4.5),
    "deleted": ("#e06c75", "#e45649", 4.5),
    "inserted": ("#98c379", "#50a14f", 4.5),
    "heading": ("#61afef", "#4078f2", 4.5),
}
_TOKEN_CATEGORIES = {}
if Token is not None:
    _TOKEN_CATEGORIES = {
        Token.Comment: "comment",
        Token.Comment.Preproc: "keyword",
        Token.Comment.PreprocFile: "string",
        Token.Keyword: "keyword",
        Token.Keyword.Constant: "constant",
        Token.Keyword.Type: "type",
        Token.Operator.Word: "keyword",
        Token.Name.Builtin: "builtin",
        Token.Name.Builtin.Pseudo: "builtin",
        Token.Name.Class: "type",
        Token.Name.Exception: "type",
        Token.Name.Namespace: "type",
        Token.Name.Function: "function",
        Token.Name.Decorator: "function",
        Token.Name.Label: "function",
        Token.Name.Tag: "tag",
        Token.Name.Attribute: "attribute",
        Token.Name.Variable: "variable",
        Token.Name.Constant: "constant",
        Token.Name.Entity: "constant",
        Token.Literal.String: "string",
        Token.Literal.String.Escape: "escape",
        Token.Literal.String.Interpol: "escape",
        Token.Literal.Number: "constant",
        Token.Generic.Deleted: "deleted",
        Token.Generic.Inserted: "inserted",
        Token.Generic.Heading: "heading",
        Token.Generic.Subheading: "heading",
        Token.Generic.Prompt: "comment",
    }


@functools.lru_cache(maxsize=None)
def token_category(token):
    """Categoria de cor de um tipo de token do Pygments (ou None: cor do texto)."""
    while token is not None:
        category = _TOKEN_CATEGORIES.get(token)
        if category:
            return category
        token = token.parent
    return None


def code_token_colors(base, text):
    """Cor de cada categoria, legível sobre ``base`` (tema claro ou escuro)."""
    dark = _relative_luminance(base) < 0.4
    return {
        category: _readable(QColor(on_dark if dark else on_light), base, text, minimum)
        for category, (on_dark, on_light, minimum) in _CODE_CATEGORY_COLORS.items()
    }


def code_token_formats(base, text):
    formats = {}
    for category, color in code_token_colors(base, text).items():
        fmt = QTextCharFormat()
        fmt.setForeground(color)
        if category == "comment":
            fmt.setFontItalic(True)
        elif category == "heading":
            fmt.setFontWeight(QFont.Weight.Bold)
        formats[category] = fmt
    return formats


def code_highlight_css():
    """CSS das cores do código no HTML exportado (as mesmas do editor)."""
    if not code_highlighting_available():
        return ""
    selectors = {}
    for token, short in STANDARD_TYPES.items():
        category = token_category(token) if short else None
        if category:
            selectors.setdefault(category, []).append(f".codehilite .{short}")

    def rules(colors):
        lines = []
        for category in sorted(selectors):
            extra = {"comment": " font-style: italic;", "heading": " font-weight: bold;"}.get(category, "")
            lines.append(f"{', '.join(selectors[category])} {{ color: {colors[category].name()};{extra} }}")
        return "\n".join(lines)

    light = rules(code_token_colors(QColor("#ffffff"), QColor("#1f2328")))
    dark = rules(code_token_colors(QColor("#141618"), QColor("#e6e6e6")))
    return (
        f"{light}\n@media (prefers-color-scheme: dark) {{\n{dark}\n}}\n"
        f"@media print {{\n{light}\n}}\n"
    )


def _utf16_offsets(text):
    """Posição em UTF-16 de cada caractere (+ o fim), se houver emoji etc."""
    if text.isascii() or all(ord(char) <= 0xFFFF for char in text):
        return None
    offsets = [0]
    for char in text:
        offsets.append(offsets[-1] + (2 if ord(char) > 0xFFFF else 1))
    return offsets


def lex_code_lines(lexer, lines):
    """Faixas coloridas de cada linha e o "estado" de cada linha, ou None.

    O bloco é lido inteiro (textos e comentários de várias linhas ficam
    certos). Faixas: (início, tamanho, categoria), em UTF-16 como o Qt. O
    estado de cada linha resume as cores das linhas seguintes do bloco: se
    uma edição muda o que vem depois (ex.: abrir um texto de várias linhas),
    o estado muda e o Qt recolore as linhas de baixo.
    """
    text = "\n".join(lines) + "\n"
    if len(text) > CODE_HIGHLIGHT_MAX_CHARS:
        return None
    starts, position = [], 0
    for line in lines:
        starts.append(position)
        position += len(line) + 1
    ranges = [[] for _ in lines]
    try:
        for index, token, value in lexer.get_tokens_unprocessed(text):
            category = token_category(token)
            end = index + len(value)
            while category and index < end:
                row = bisect.bisect_right(starts, index) - 1
                line_end = starts[row] + len(lines[row])
                if index >= line_end:  # a quebra de linha entre duas linhas
                    index = line_end + 1
                    continue
                stop = min(end, line_end)
                ranges[row].append((index - starts[row], stop - index, category))
                index = stop
    except Exception:  # um lexer com defeito não pode derrubar o editor
        return None
    for row, line in enumerate(lines):
        offsets = _utf16_offsets(line) if ranges[row] else None
        if offsets is not None:
            ranges[row] = [
                (offsets[start], offsets[start + size] - offsets[start], category)
                for start, size, category in ranges[row]
            ]
    states, summary = [0] * len(lines), 1
    for row in range(len(lines) - 1, -1, -1):
        states[row] = summary & 0x0FFFFFFF
        summary = hash((tuple(ranges[row]), summary))
    return ranges, states


class _CodeGroup:
    """Cache do último bloco de código lido pelo Pygments."""

    __slots__ = ("first", "lines", "key", "ranges", "states")

    def __init__(self, first, lines, key, ranges, states):
        self.first, self.lines, self.key = first, lines, key
        self.ranges, self.states = ranges, states

    def line(self, number, text, key):
        """Índice da linha no cache, se ele ainda vale para ela; senão None."""
        index = number - self.first
        if key == self.key and 0 <= index < len(self.lines) and self.lines[index] == text:
            return index
        return None


class CodeBlockHighlighter(QSyntaxHighlighter):
    """Colore os blocos de código da aba Visual conforme a linguagem.

    Só exibição: o documento não muda. ``paper``: cores para papel branco
    (exportar PDF). ``suspended``: nada é feito enquanto o documento é
    montado (``set_html_document`` recolore tudo uma vez no fim).
    """

    def __init__(self, document, paper=False):
        super().__init__(document)
        self.paper = paper
        self.suspended = False
        self._group = None
        # Último bloco grande demais para colorir: (chave, revisão do documento).
        # Evita medir o bloco de novo a cada linha dele até a próxima edição.
        self._too_big = None
        self._formats = {}
        # Abreviações do documento (VisualTextEdit.set_abbreviations).
        self.abbreviations_re = None
        self._abbreviation_format = QTextCharFormat()
        self._abbreviation_format.setUnderlineStyle(QTextCharFormat.UnderlineStyle.DotLine)
        self.update_colors()

    def update_colors(self):
        if self.paper:
            base, text = QColor(Qt.GlobalColor.white), QColor(Qt.GlobalColor.black)
        else:
            palette = QApplication.palette()
            base = palette.color(QPalette.ColorRole.Base)
            text = palette.color(QPalette.ColorRole.Text)
        self._formats = code_token_formats(base, text)
        self._group = None

    def highlightBlock(self, text):
        if self.suspended:
            # Sem cores e sem mexer no estado do parágrafo: durante a montagem
            # ele ainda marca o início de cada bloco (apply_code_marks).
            return
        block = self.currentBlock()
        fmt = block.blockFormat()
        group = None
        if fmt.nonBreakableLines():
            group = self._group_of(block, text, fmt)
        elif self._group is not None and 0 <= block.blockNumber() - self._group.first < len(self._group.lines):
            self._group = None  # uma linha do bloco em cache deixou de ser código
        if group is None:
            self.setCurrentBlockState(-1)
            if self.abbreviations_re is not None and not fmt.nonBreakableLines():
                offsets = _utf16_offsets(text)
                for match in self.abbreviations_re.finditer(text):
                    start, end = (offsets[match.start()], offsets[match.end()]) if offsets else match.span()
                    self.setFormat(start, end - start, self._abbreviation_format)
            return
        index = block.blockNumber() - group.first
        for start, size, category in group.ranges[index]:
            self.setFormat(start, size, self._formats[category])
        self.setCurrentBlockState(group.states[index])

    def _group_of(self, block, text, fmt):
        language = code_language(fmt)
        lexer = code_lexer(language)
        if lexer is None:
            return None
        key = (code_block_id(fmt), language)
        if self._group is not None and self._group.line(block.blockNumber(), text, key) is not None:
            return self._group
        revision = self.document().revision()
        if self._too_big == (key, revision):
            return None
        extent = code_block_range(block, limit=CODE_HIGHLIGHT_MAX_LINES)
        if extent is None:
            self._too_big = (key, revision)
            return None
        first, last = extent
        lines, current = [], first
        while True:
            lines.append(current.text())
            if current == last:
                break
            current = current.next()
        lexed = lex_code_lines(lexer, lines)
        if lexed is None:
            return None
        self._group = _CodeGroup(first.blockNumber(), lines, key, *lexed)
        return self._group


def code_background_colors(base, text):
    """(fundo, borda) dos blocos de código: um tom acima do fundo do texto."""
    return _mix(text, base, 0.07), _mix(text, base, 0.18)


def code_block_rects(document, start_block, bottom, right, page_height=None):
    """Retângulos (coordenadas do documento) dos blocos de código.

    Percorre a partir de ``start_block`` até ``bottom``; cada bloco de
    código vira um retângulo até a margem ``right`` (no PDF, um por página).
    Devolve [(retângulo, identidade, nº do 1º parágrafo, nº do último)].
    """
    layout = document.documentLayout()
    rects, current = [], None
    block = start_block
    while block.isValid():
        rect = layout.blockBoundingRect(block)
        if rect.top() > bottom:
            break
        fmt = block.blockFormat()
        if fmt.nonBreakableLines() and rect.height() > 0:
            code_id = code_block_id(fmt)
            page = int(rect.top() // page_height) if page_height else 0
            number = block.blockNumber()
            if current and current[1] == code_id and current[4] == page and current[3] == number - 1:
                current[0] = current[0].united(rect)
                current[3] = number
            else:
                if current is None and _in_code_block(block.previous(), code_id) and not page_height:
                    rect = rect.adjusted(0, -10000, 0, 0)  # o bloco começa acima da área visível
                current = [QRectF(rect), code_id, number, number, page]
                rects.append(current)
        else:
            current = None
        block = block.next()
    result = []
    for rect, code_id, first, last, _page in rects:
        rect = QRectF(rect.left() - 4, rect.top() - 2, max(rect.right(), right) - rect.left() + 8, rect.height() + 4)
        result.append((rect, code_id, first, last))
    return result


def paint_code_backgrounds(painter, rects, fill, border, offset=QPointF()):
    if not rects:
        return
    painter.save()
    painter.setRenderHint(QPainter.RenderHint.Antialiasing)
    painter.setPen(QPen(border, 1))
    painter.setBrush(fill)
    for rect, *_ in rects:
        painter.drawRoundedRect(rect.translated(-offset).adjusted(0.5, 0.5, -0.5, -0.5), 4, 4)
    painter.restore()


class CodeLanguageDialog(QDialog):
    """Linguagem do bloco de código: sugestões, mas aceita qualquer nome."""

    def __init__(self, parent=None, language=""):
        super().__init__(parent)
        self.setWindowTitle(self.tr("Code Block Language"))
        self.setWindowIcon(duotone_icon("code"))

        self.combo = QComboBox()
        self.combo.setEditable(True)
        self.combo.setInsertPolicy(QComboBox.InsertPolicy.NoInsert)
        self.combo.addItems(COMMON_CODE_LANGUAGES)
        self.combo.setCurrentIndex(-1)
        self.combo.setEditText(language)
        self.combo.setMinimumWidth(220)
        completer = self.combo.completer()
        completer.setCompletionMode(QCompleter.CompletionMode.PopupCompletion)
        completer.setFilterMode(Qt.MatchFlag.MatchContains)
        completer.setCaseSensitivity(Qt.CaseSensitivity.CaseInsensitive)

        form = QFormLayout()
        form.addRow(self.tr("&Language:"), self.combo)

        hint = QLabel(self.tr("Leave empty for a code block without language (no colors)."))
        hint.setForegroundRole(QPalette.ColorRole.PlaceholderText)

        buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel
        )
        buttons.button(QDialogButtonBox.StandardButton.Ok).setText(self.tr("OK"))
        buttons.button(QDialogButtonBox.StandardButton.Cancel).setText(self.tr("Cancel"))
        buttons.accepted.connect(self.accept)
        buttons.rejected.connect(self.reject)

        layout = QVBoxLayout(self)
        layout.addLayout(form)
        layout.addWidget(hint)
        layout.addWidget(buttons)
        layout.setSizeConstraint(QLayout.SizeConstraint.SetFixedSize)

        self.combo.setFocus()
        self.combo.lineEdit().selectAll()

    def language(self):
        return clean_code_language(self.combo.currentText())


# ---------------------------------------------------------------------- #
# Sintaxe estendida: notas de rodapé, definições, abreviações e fórmulas
# ---------------------------------------------------------------------- #
# Notas de rodapé ([^1]) e listas de definição (Termo / ":   definição") vêm
# do Python-Markdown ("extra"). Na aba Visual, cada parágrafo de uma nota ou
# definição guarda no próprio formato o que é (como os blocos de código).
# Abreviações (*[HTML]: ...) valem para o documento todo e ficam em
# VisualTextEdit.abbreviations. Fórmulas ($...$ e $$...$$) viram imagens
# desenhadas na hora, cujo nome guarda o LaTeX exatamente como foi escrito.
FOOTNOTE_PROPERTY = QTextFormat.Property.UserProperty + 3
DEFINITION_PROPERTY = QTextFormat.Property.UserProperty + 4
DEFINITION_INDENT = 30
FOOTNOTE_HREF_PREFIX = "#fn:"
# Estado de parágrafo das marcas de notas e definições no HTML (os blocos de
# código usam números pequenos, ver mark_code_blocks).
_BLOCK_MARK_BASE = 1_000_000
_BLOCK_MARK_TAG_RE = re.compile(r"<(\w+)\b([^>]*?-qt-user-state:\s*(\d+)[^>]*)>")
_TAG_ATTRIBUTES_RE = re.compile(r"<\w+\b([^>]*)>")
_USER_STATE_ATTR_RE = re.compile(r"-qt-user-state:\s*(\d+)")
_BRMARK_ATTR_RE = re.compile(r'\bdata-brmark="([^"]*)"')
_ABBREVIATIONS_COMMENT_RE = re.compile(r"<!--brmark-abbreviations:([A-Za-z0-9_=-]*)-->")
_ABBREVIATION_LINE_RE = re.compile(r"^\*\[([^\]\n]+)\]:[ \t]*(.*)$")
_FENCE_LINE_RE = re.compile(r"^\s{0,3}(`{3,}|~{3,})")
FORMULA_URL_PREFIX = "brmark-math:"


# Marca-texto (==texto==): fundo amarelo e texto escuro, legíveis nos dois temas.
HIGHLIGHT_BACKGROUND = QColor("#ffe76a")
HIGHLIGHT_FOREGROUND = QColor("#1f2328")
HIGHLIGHT_PROPERTY = QTextFormat.Property.UserProperty + 5
_HIGHLIGHT_PATTERN = r"(?<![=\\])==(?=[^\s=])(.+?)(?<=[^\s=\\])==(?!=)"
_HIGHLIGHT_TEXT_RE = re.compile(_HIGHLIGHT_PATTERN, re.S)
_HIGHLIGHT_STYLE_RE = re.compile(r"background-color:\s*" + HIGHLIGHT_BACKGROUND.name(), re.I)


def highlight_format():
    fmt = QTextCharFormat()
    fmt.setBackground(HIGHLIGHT_BACKGROUND)
    fmt.setForeground(HIGHLIGHT_FOREGROUND)
    fmt.setProperty(HIGHLIGHT_PROPERTY, True)
    return fmt


def is_highlight(fmt):
    """Marca-texto: o do próprio BrMark (vindo do arquivo ou de uma cópia).
    Outros fundos coloridos não são Markdown e saem ao colar/abrir."""
    if fmt.boolProperty(HIGHLIGHT_PROPERTY):
        return True
    if not fmt.hasProperty(QTextFormat.Property.BackgroundBrush):
        return False
    brush = fmt.background()
    return brush.style() != Qt.BrushStyle.NoBrush and brush.color().rgb() == HIGHLIGHT_BACKGROUND.rgb()


def without_highlight(fmt):
    plain = QTextCharFormat(fmt)
    plain.clearBackground()
    plain.clearForeground()
    plain.clearProperty(HIGHLIGHT_PROPERTY)
    return plain


class HighlightInlineProcessor(InlineProcessor):
    """==texto== do Markdown: <mark> na página exportada; no editor, o fundo
    e a cor que a aba Visual reconhece (is_highlight)."""

    def __init__(self, pattern, md, export):
        super().__init__(pattern, md)
        self.export = export

    def handleMatch(self, match, data):
        if self.export:
            element = etree.Element("mark")
        else:
            element = etree.Element("span")
            element.set("style", f"background-color:{HIGHLIGHT_BACKGROUND.name()}; color:{HIGHLIGHT_FOREGROUND.name()}")
        element.text = match.group(1)
        return element, match.start(0), match.end(0)


def footnote_label(block_format):
    return block_format.stringProperty(FOOTNOTE_PROPERTY)


def definition_role(block_format):
    """ "dt" (termo), "dd" (definição) ou "" (parágrafo comum)."""
    return block_format.stringProperty(DEFINITION_PROPERTY)


def footnote_reference_format(label):
    """Referência de nota: número sobrescrito com link para a nota."""
    fmt = link_format(FOOTNOTE_HREF_PREFIX + label)
    fmt.setVerticalAlignment(QTextCharFormat.VerticalAlignment.AlignSuperScript)
    return fmt


def mark_extended_blocks(html):
    """HTML do Python-Markdown -> parágrafos de notas e definições marcados.

    As notas ficam no fim, numa lista; a linha (<hr>) e o "↩" que o
    Python-Markdown acrescenta não fazem parte do texto e saem. Cada
    parágrafo leva no estado (``-qt-user-state``) o número da marca, que
    ``apply_block_marks`` lê depois do ``setHtml``.
    """
    if 'class="footnote"' not in html and "<dl>" not in html:
        return html
    soup = BeautifulSoup(html, "html.parser")
    numbers = itertools.count(_BLOCK_MARK_BASE)

    def mark(tag, value):
        tag["style"] = f"-qt-user-state:{next(numbers)};" + (tag.get("style") or "")
        tag["data-brmark"] = value

    for box in soup.find_all("div", class_="footnote"):
        for line in box.find_all("hr", recursive=False):
            line.decompose()
        for item in box.find_all("li", id=re.compile(r"^fn:")):
            label = item["id"][3:]
            for back in item.find_all("a", class_="footnote-backref"):
                before = back.previous_sibling
                if isinstance(before, NavigableString) and before.endswith("\xa0"):
                    before.replace_with(before[:-1])
                back.decompose()
            for paragraph in item.find_all("p", recursive=False) or [item]:
                mark(paragraph, "fn:" + label)
    for box in soup.find_all("dl"):
        for item in box.find_all(["dt", "dd"], recursive=False):
            for paragraph in item.find_all("p", recursive=False) or [item]:
                mark(paragraph, item.name)
    return str(soup)


def apply_block_marks(document, html):
    """Depois do setHtml: o que cada parágrafo marcado é (nota ou definição)."""
    marks = {}
    for match in _TAG_ATTRIBUTES_RE.finditer(html):  # atributos em qualquer ordem
        state = _USER_STATE_ATTR_RE.search(match.group(1))
        value = _BRMARK_ATTR_RE.search(match.group(1))
        if state and value and int(state.group(1)) >= _BLOCK_MARK_BASE:
            marks[int(state.group(1))] = unescape_html(value.group(1))
    if not marks:
        return
    found = []
    for block in _iter_blocks(document):
        value = marks.get(block.userState())
        if value is not None:
            block.setUserState(-1)
            found.append((block.position(), value))
    cursor = QTextCursor(document)
    for position, value in found:
        cursor.setPosition(position)
        fmt = cursor.blockFormat()
        if value.startswith("fn:"):
            fmt.setProperty(FOOTNOTE_PROPERTY, value[3:])
        else:
            fmt.setProperty(DEFINITION_PROPERTY, value)
            fmt.setLeftMargin(DEFINITION_INDENT if value == "dd" else 0)
        cursor.setBlockFormat(fmt)


def extended_block_marks(document):
    """[(nº do parágrafo, marca)] das notas e definições, em ordem."""
    marks = []
    for block in _iter_blocks(document):
        fmt = block.blockFormat()
        label = footnote_label(fmt)
        role = definition_role(fmt)
        if label:
            marks.append((block.blockNumber(), "fn:" + label))
        elif role:
            marks.append((block.blockNumber(), role))
    return marks


def tag_block_marks(html, values):
    """Põe a marca (data-brmark) em cada tag com o estado de parágrafo dela."""

    def tagged(match):
        index = int(match.group(3)) - _BLOCK_MARK_BASE
        if not 0 <= index < len(values):
            return match.group(0)
        value = escape_html(values[index], quote=True)
        return f'<{match.group(1)}{match.group(2)} data-brmark="{value}">'

    return _BLOCK_MARK_TAG_RE.sub(tagged, html)


def split_document_extras(body):
    """Prepara o HTML do editor para o Markdown.

    Devolve (HTML, notas, referências, abreviações): as notas (rótulo ->
    parágrafos em HTML) e as abreviações vão no fim do Markdown; cada
    referência de nota vira um marcador trocado por ``[^rótulo]`` no fim
    (o rótulo não pode ser escapado). Termos e definições viram <dl>.
    """
    if "data-brmark=" not in body and FOOTNOTE_HREF_PREFIX not in body and "brmark-abbreviations" not in body:
        return body, {}, {}, {}
    soup = BeautifulSoup(body, "html.parser")
    abbreviations = {}
    for comment in soup.find_all(string=lambda s: isinstance(s, Comment)):
        if comment.startswith("brmark-abbreviations:"):
            abbreviations = abbreviations_from_html(f"<!--{comment}-->")
            comment.extract()
    references = {}
    for anchor in soup.find_all("a", href=re.compile("^" + re.escape(FOOTNOTE_HREF_PREFIX))):
        token = f"BRMARKFOOTNOTE{len(references)}REF"
        references[token] = anchor["href"][len(FOOTNOTE_HREF_PREFIX):]
        anchor.replace_with(token)
    notes = {}
    for tag in soup.find_all(attrs={"data-brmark": re.compile(r"^fn:")}):
        notes.setdefault(tag["data-brmark"][3:], []).append(tag.decode_contents())
        tag.decompose()
    for box in soup.find_all(["ol", "ul"]):
        if box.find("li") is None:
            box.decompose()
    for tag in soup.find_all(attrs={"data-brmark": ["dt", "dd"]}):
        tag.name, tag.attrs = tag["data-brmark"], {}
    for item in soup.find_all(["dt", "dd"]):
        if item.parent is None or item.parent.name == "dl":
            continue
        box = soup.new_tag("dl")
        item.insert_before(box)
        node = item
        while node is not None and node.name in ("dt", "dd"):
            following = node.find_next_sibling()
            box.append(node.extract())
            node = following
    return str(soup), notes, references, abbreviations


def markdown_abbreviations(md, raw):
    """Abreviações do documento (*[HTML]: ...), como o Python-Markdown leu."""
    for extension in md.registeredExtensions:
        if type(extension).__name__ == "AbbrExtension" and isinstance(getattr(extension, "abbrs", None), dict):
            return dict(extension.abbrs)
    # Python-Markdown < 3.6: lê as linhas de definição (fora do código).
    found, fence = {}, None
    for line in raw.splitlines():
        match = _FENCE_LINE_RE.match(line)
        if match and (fence is None or match.group(1)[0] == fence):
            fence = None if fence else match.group(1)[0]
            continue
        definition = None if fence else _ABBREVIATION_LINE_RE.match(line)
        if definition:
            found[definition.group(1).strip()] = definition.group(2).strip()
    return found


def abbreviations_comment(abbreviations):
    """Comentário HTML que leva as abreviações junto do documento."""
    if not abbreviations:
        return ""
    data = base64.urlsafe_b64encode(json.dumps(abbreviations, ensure_ascii=False).encode()).decode()
    return f"<!--brmark-abbreviations:{data}-->"


def abbreviations_from_html(html):
    match = _ABBREVIATIONS_COMMENT_RE.search(html)
    if not match:
        return {}
    try:
        return {str(k): str(v) for k, v in json.loads(base64.urlsafe_b64decode(match.group(1)).decode()).items()}
    except (ValueError, TypeError, AttributeError):
        return {}


def abbreviations_markdown(abbreviations):
    if not abbreviations:
        return ""
    return "\n\n" + "\n".join(f"*[{key}]: {value}" for key, value in abbreviations.items()) + "\n"


def abbreviations_regex(abbreviations):
    """Expressão que acha as abreviações como palavras inteiras (ou None)."""
    keys = sorted((key for key in abbreviations if key), key=len, reverse=True)
    if not keys:
        return None
    return re.compile(r"(?<!\w)(?:" + "|".join(re.escape(key) for key in keys) + r")(?!\w)")


# --- Fórmulas -------------------------------------------------------------- #
def formula_url(tex, display):
    """Nome da imagem de uma fórmula: guarda o LaTeX intacto (base64)."""
    data = base64.urlsafe_b64encode(tex.encode("utf-8")).decode()
    return f"{FORMULA_URL_PREFIX}{'d' if display else 'i'}:{data}"


def formula_from_url(name):
    """(LaTeX, em bloco?) de uma imagem de fórmula, ou None."""
    if not name.startswith(FORMULA_URL_PREFIX):
        return None
    try:
        kind, data = name[len(FORMULA_URL_PREFIX):].split(":", 1)
        return base64.urlsafe_b64decode(data.encode()).decode("utf-8"), kind == "d"
    except (ValueError, UnicodeDecodeError):
        return None


def formula_markdown(tex, display):
    return f"$${tex}$$" if display else f"${tex}$"


def formula_rendering_available():
    return ziamath is not None


class MathInlineProcessor(InlineProcessor):
    """$...$ e $$...$$ do Markdown.

    No editor viram uma imagem cujo nome guarda o LaTeX (a aba Visual a
    desenha, e ela volta ao arquivo exatamente como foi escrita). Ao exportar
    HTML viram SVG (ou continuam texto, sem o desenhador).
    """

    def __init__(self, pattern, md, display, export):
        super().__init__(pattern, md)
        self.display, self.export = display, export

    def handleMatch(self, match, data):
        tex = match.group(1)
        if not self.export:
            element = etree.Element("img")
            element.set("src", formula_url(tex, self.display))
            return element, match.start(0), match.end(0)
        svg = formula_svg(tex, self.display)
        if svg is None:
            element = etree.Element("span")
            element.text = AtomicString(match.group(0))
            return element, match.start(0), match.end(0)
        return self.md.htmlStash.store(svg), match.start(0), match.end(0)


def formula_svg(tex, display):
    """SVG da fórmula para a página HTML exportada (ou None)."""
    if ziamath is None:
        return None
    try:
        math = ziamath.Latex(tex, size=18, color="currentColor", inline=not display)
        svg = math.svg()
        descent = -math.getyofst()
    except Exception:
        return None
    if display:
        return f'<div class="math-display">{svg}</div>'
    return f'<span class="math" style="vertical-align:{-descent:.1f}px">{svg}</span>'


def _formula_source_image(tex, color, pixel_size, display):
    """Sem o desenhador (ou com LaTeX que ele não entende): o próprio texto."""
    font = QFont("monospace")
    font.setStyleHint(QFont.StyleHint.Monospace)
    font.setPixelSize(max(int(pixel_size), 6))
    metrics = QFontMetricsF(font)
    text = formula_markdown(tex, display)
    image = QImage(
        max(int(metrics.horizontalAdvance(text)) + 2, 1),
        max(int(metrics.height()) + 2, 1),
        QImage.Format.Format_ARGB32_Premultiplied,
    )
    image.fill(Qt.GlobalColor.transparent)
    painter = QPainter(image)
    painter.setFont(font)
    painter.setPen(color)
    painter.drawText(QPointF(1, 1 + metrics.ascent()), text)
    painter.end()
    return image, 1 + metrics.ascent()


def render_formula(tex, display, color, pixel_size, ratio=1.0, x_height=None):
    """Imagem (QImage) da fórmula, na cor do texto e na escala da tela.

    Fórmula na linha (``x_height`` = altura do "x" da fonte do texto): a
    imagem ganha folga em cima ou embaixo para que, alinhada ao meio pelo Qt,
    a linha de base da fórmula caia na linha de base do texto.
    """
    image, ascent = None, 0.0
    if ziamath is not None:
        try:
            math = ziamath.Latex(tex, size=pixel_size * ratio, color=color.name(), inline=not display)
            _width, height = math.getsize()
            descent = -math.getyofst()
            buffer = QBuffer()
            buffer.setData(QByteArray(math.svg().encode("utf-8")))
            buffer.open(QIODevice.OpenModeFlag.ReadOnly)
            image = QImageReader(buffer, b"svg").read()
            if image.isNull():
                image = None
            else:
                ascent = image.height() * (height - descent) / height if height else image.height()
        except Exception:  # LaTeX que o desenhador não entende: mostra o texto
            image = None
    if image is None:
        image, ascent = _formula_source_image(tex, color, pixel_size * ratio, display)
    if not display and x_height:
        # O Qt põe a linha de base a (altura + x/2) / 2 do topo (AlignMiddle).
        gap = image.height() + x_height * ratio / 2 - 2 * ascent
        top, bottom = (int(round(gap)), 0) if gap > 0 else (0, int(round(-gap)))
        if top or bottom:
            padded = QImage(image.width(), image.height() + top + bottom, QImage.Format.Format_ARGB32_Premultiplied)
            padded.fill(Qt.GlobalColor.transparent)
            painter = QPainter(padded)
            painter.drawImage(0, top, image)
            painter.end()
            image = padded
    image.setDevicePixelRatio(ratio)
    return image


def formula_metrics(font, display):
    """(tamanho em pixels, altura do "x") da fórmula para a fonte do texto."""
    pixel_size = QFontInfo(font).pixelSize() * (1.15 if display else 1.05)
    return pixel_size, QFontMetricsF(font).xHeight()


def formula_names(document):
    """Nomes de imagem de todas as fórmulas do documento."""
    names = []
    for block in _iter_blocks(document):
        for fragment in _fragments(block):
            fmt = fragment.charFormat()
            if fmt.isImageFormat() and fmt.toImageFormat().name().startswith(FORMULA_URL_PREFIX):
                names.append(fmt.toImageFormat().name())
    return names


def prepare_formulas(document, cursor=None):
    """Fórmulas na linha alinhadas ao texto; em bloco, no centro do parágrafo."""
    cursor = cursor or QTextCursor(document)
    for block in _iter_blocks(document):
        fragments = list(_fragments(block))
        for fragment in fragments:
            fmt = fragment.charFormat()
            if not fmt.isImageFormat():
                continue
            formula = formula_from_url(fmt.toImageFormat().name())
            if formula is None:
                continue
            tex, display = formula
            if display:
                if len(fragments) == 1 and block.blockFormat().alignment() != Qt.AlignmentFlag.AlignHCenter:
                    cursor.setPosition(block.position())
                    block_fmt = cursor.blockFormat()
                    block_fmt.setAlignment(Qt.AlignmentFlag.AlignHCenter)
                    cursor.setBlockFormat(block_fmt)
            elif fmt.verticalAlignment() != QTextCharFormat.VerticalAlignment.AlignMiddle:
                image = QTextImageFormat(fmt.toImageFormat())
                image.setVerticalAlignment(QTextCharFormat.VerticalAlignment.AlignMiddle)
                _select(cursor, fragment.position(), fragment.position() + fragment.length())
                cursor.setCharFormat(image)


class FormulaDialog(QDialog):
    """Inserir/editar fórmula: o LaTeX, se é em bloco e a prévia ao vivo."""

    def __init__(self, parent=None, tex="", display=False, editing=False, renderer=None):
        super().__init__(parent)
        self.setWindowTitle(self.tr("Edit Formula") if editing else self.tr("Insert Formula"))
        self.renderer = renderer
        self.source = QPlainTextEdit(tex)
        mono = QFontDatabase.systemFont(QFontDatabase.SystemFont.FixedFont)
        self.source.setFont(mono)
        self.source.setMinimumSize(460, 90)
        self.source.setTabChangesFocus(True)
        self.display_check = QCheckBox(self.tr("&Display formula (centered, on its own line)"))
        self.display_check.setChecked(display)
        self.preview = QLabel()
        self.preview.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.preview.setMinimumHeight(80)
        self.preview.setAutoFillBackground(True)
        self.preview.setBackgroundRole(QPalette.ColorRole.Base)
        hint = QLabel(
            self.tr("Examples: E=mc^2, \\frac{a}{b}, \\sqrt{x}, \\sum_{i=1}^{n} i, \\alpha")
            if formula_rendering_available()
            else self.tr("Install the ziamath package to see formulas drawn; the LaTeX is kept either way.")
        )
        hint.setWordWrap(True)
        hint.setForegroundRole(QPalette.ColorRole.PlaceholderText)

        buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel
        )
        self.ok_button = buttons.button(QDialogButtonBox.StandardButton.Ok)
        self.ok_button.setText(self.tr("OK"))
        buttons.button(QDialogButtonBox.StandardButton.Cancel).setText(self.tr("Cancel"))
        buttons.accepted.connect(self.accept)
        buttons.rejected.connect(self.reject)

        form = QFormLayout()
        form.addRow(self.tr("&LaTeX:"), self.source)
        layout = QVBoxLayout(self)
        layout.addLayout(form)
        layout.addWidget(self.display_check)
        layout.addWidget(self.preview)
        layout.addWidget(hint)
        layout.addWidget(buttons)

        self._timer = QTimer(self)
        self._timer.setSingleShot(True)
        self._timer.setInterval(200)
        self._timer.timeout.connect(self._update_preview)
        self.source.textChanged.connect(self._timer.start)
        self.display_check.toggled.connect(self._timer.start)
        self._update_preview()
        self.source.setFocus()
        self.source.selectAll()

    def _update_preview(self):
        tex, display = self.values()
        self.ok_button.setEnabled(bool(tex))
        if tex and self.renderer is not None:
            self.preview.setPixmap(QPixmap.fromImage(self.renderer(tex, display)))
        else:
            self.preview.clear()

    def values(self):
        """(LaTeX, em bloco?): sem os "$" de fora; na linha, numa linha só."""
        tex = self.source.toPlainText().strip()
        while tex.startswith("$") and tex.endswith("$") and len(tex) > 1:
            tex = tex[1:-1].strip()
        display = self.display_check.isChecked()
        if not display:
            tex = " ".join(tex.split())
        return tex, display


class AbbreviationsDialog(QDialog):
    """Abreviações do documento (*[HTML]: Hyper Text Markup Language)."""

    def __init__(self, parent=None, abbreviations=None):
        super().__init__(parent)
        self.setWindowTitle(self.tr("Abbreviations"))
        self.table = QTableWidget(0, 2)
        self.table.setHorizontalHeaderLabels([self.tr("Abbreviation"), self.tr("Meaning")])
        self.table.horizontalHeader().setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
        self.table.horizontalHeader().setSectionResizeMode(1, QHeaderView.ResizeMode.Stretch)
        self.table.verticalHeader().hide()
        self.table.setMinimumSize(460, 220)
        for key, value in (abbreviations or {}).items():
            self._add_row(key, value)

        add = QPushButton(QIcon.fromTheme("list-add"), self.tr("&Add"))
        add.clicked.connect(lambda: self._add_row("", "", edit=True))
        remove = QPushButton(QIcon.fromTheme("list-remove"), self.tr("&Remove"))
        remove.clicked.connect(self._remove_rows)
        row = QHBoxLayout()
        row.addWidget(add)
        row.addWidget(remove)
        row.addStretch(1)

        hint = QLabel(
            self.tr("In the Visual tab, each abbreviation gets a dotted underline; hover it to see the meaning.")
        )
        hint.setWordWrap(True)
        hint.setForegroundRole(QPalette.ColorRole.PlaceholderText)

        buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel
        )
        buttons.button(QDialogButtonBox.StandardButton.Ok).setText(self.tr("OK"))
        buttons.button(QDialogButtonBox.StandardButton.Cancel).setText(self.tr("Cancel"))
        buttons.accepted.connect(self.accept)
        buttons.rejected.connect(self.reject)

        layout = QVBoxLayout(self)
        layout.addWidget(self.table)
        layout.addLayout(row)
        layout.addWidget(hint)
        layout.addWidget(buttons)
        if not self.table.rowCount():
            self._add_row("", "", edit=True)

    def _add_row(self, key, value, edit=False):
        row = self.table.rowCount()
        self.table.insertRow(row)
        self.table.setItem(row, 0, QTableWidgetItem(key))
        self.table.setItem(row, 1, QTableWidgetItem(value))
        if edit:
            self.table.setCurrentCell(row, 0)
            self.table.editItem(self.table.item(row, 0))

    def _remove_rows(self):
        for row in sorted({index.row() for index in self.table.selectedIndexes()}, reverse=True):
            self.table.removeRow(row)

    def values(self):
        """Sigla -> significado (linhas sem sigla são ignoradas)."""
        result = {}
        for row in range(self.table.rowCount()):
            key = (self.table.item(row, 0).text() if self.table.item(row, 0) else "").strip()
            value = (self.table.item(row, 1).text() if self.table.item(row, 1) else "").strip()
            key = re.sub(r"[\]\[\n]", "", key)  # "]" e "[" quebrariam o *[sigla]:
            if key:
                result[key] = value
        return result


class LinkDialog(QDialog):
    """Diálogo Inserir/Editar link: texto exibido e endereço."""

    REMOVE = 2  # resultado do botão "Remover link"

    def __init__(self, parent=None, text="", href="", editing=False):
        super().__init__(parent)
        self.setWindowTitle(self.tr("Edit Link") if editing else self.tr("Insert Link"))
        self.setWindowIcon(duotone_icon("link"))

        self.text_edit = QLineEdit(text)
        self.text_edit.setPlaceholderText(self.tr("Same as the address if left empty"))
        self.href_edit = QLineEdit(href)
        self.href_edit.setPlaceholderText(self.tr("https://example.com"))
        self.href_edit.setMinimumWidth(320)

        form = QFormLayout()
        form.addRow(self.tr("&Text:"), self.text_edit)
        form.addRow(self.tr("&Address:"), self.href_edit)

        hint = QLabel(self.tr("A file (other.md) or an e-mail address also works."))
        hint.setForegroundRole(QPalette.ColorRole.PlaceholderText)

        buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel
        )
        self.ok_button = buttons.button(QDialogButtonBox.StandardButton.Ok)
        self.ok_button.setText(self.tr("OK"))
        buttons.button(QDialogButtonBox.StandardButton.Cancel).setText(self.tr("Cancel"))
        if editing:
            remove = QPushButton(self.tr("Remove Link"))
            buttons.addButton(remove, QDialogButtonBox.ButtonRole.DestructiveRole)
            remove.clicked.connect(lambda: self.done(self.REMOVE))
        buttons.accepted.connect(self.accept)
        buttons.rejected.connect(self.reject)

        layout = QVBoxLayout(self)
        layout.addLayout(form)
        layout.addWidget(hint)
        layout.addWidget(buttons)
        layout.setSizeConstraint(QLayout.SizeConstraint.SetFixedSize)

        # OK só com endereço preenchido.
        self.href_edit.textChanged.connect(
            lambda value: self.ok_button.setEnabled(bool(value.strip()))
        )
        self.ok_button.setEnabled(bool(href.strip()))
        (self.href_edit if text else self.text_edit).setFocus()

    def values(self):
        """(texto, endereço normalizado)."""
        return self.text_edit.text().strip(), normalize_href(self.href_edit.text())


class InsertTableDialog(QDialog):
    """Pequeno diálogo para escolher o número de linhas e colunas."""

    def __init__(self, parent=None, rows=3, columns=3):
        super().__init__(parent)
        self.setWindowTitle(self.tr("Insert Table"))
        self.setWindowIcon(duotone_icon("table-insert"))

        self.rows_spin = QSpinBox()
        self.rows_spin.setRange(1, 500)
        self.rows_spin.setValue(rows)
        self.columns_spin = QSpinBox()
        self.columns_spin.setRange(1, 50)
        self.columns_spin.setValue(columns)

        form = QFormLayout()
        form.addRow(self.tr("&Rows:"), self.rows_spin)
        form.addRow(self.tr("&Columns:"), self.columns_spin)

        hint = QLabel(self.tr("The first row is the table header."))
        hint.setForegroundRole(QPalette.ColorRole.PlaceholderText)

        buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel
        )
        buttons.button(QDialogButtonBox.StandardButton.Ok).setText(self.tr("OK"))
        buttons.button(QDialogButtonBox.StandardButton.Cancel).setText(self.tr("Cancel"))
        buttons.accepted.connect(self.accept)
        buttons.rejected.connect(self.reject)

        layout = QVBoxLayout(self)
        layout.addLayout(form)
        layout.addWidget(hint)
        layout.addWidget(buttons)
        layout.setSizeConstraint(QLayout.SizeConstraint.SetFixedSize)

        self.rows_spin.setFocus()
        self.rows_spin.selectAll()

    def values(self):
        return self.rows_spin.value(), self.columns_spin.value()


# ---------------------------------------------------------------------- #
# Painel lateral: arquivos, busca nos documentos e sumário
# ---------------------------------------------------------------------- #
DOCUMENT_PATTERNS = ["*.md", "*.markdown", "*.txt"]
_DOCUMENT_EXTENSIONS = (".md", ".markdown", ".txt")
_SKIPPED_FOLDERS = {"node_modules", "__pycache__"}
SEARCH_MAX_RESULTS = 1000
SEARCH_MAX_FILE_SIZE = 4 * 1024 * 1024
_ATX_HEADING_RE = re.compile(r"^\s{0,3}(#{1,6})[ \t]+(.*?)[ \t]*#*[ \t]*$")


def document_files(root):
    """Documentos (.md, .markdown, .txt) da pasta e subpastas, em ordem;
    pastas ocultas (.git, .venv...) ficam de fora."""
    for folder, subfolders, names in os.walk(root):
        subfolders[:] = sorted(
            name for name in subfolders if not name.startswith(".") and name not in _SKIPPED_FOLDERS
        )
        for name in sorted(names, key=str.casefold):
            if name.lower().endswith(_DOCUMENT_EXTENSIONS) and not name.startswith("."):
                yield os.path.join(folder, name)


class DocumentSearch(QThread):
    """Busca um texto nos documentos de uma pasta, em segundo plano.

    Emite ``found(geração, arquivo, [(linha, trecho, nº da ocorrência)])`` a
    cada arquivo com resultados. ``texts``: arquivo -> texto a usar no lugar
    do que está no disco (o documento aberto, com o que ainda não foi salvo).
    """

    found = pyqtSignal(int, str, list)

    def __init__(self, generation, root, query, texts=None, parent=None):
        super().__init__(parent)
        self.generation, self.root, self.query = generation, root, query
        self.texts = texts or {}
        self.cancelled = False

    def run(self):
        needle, total = self.query.casefold(), 0
        for path in document_files(self.root):
            if self.cancelled or total >= SEARCH_MAX_RESULTS:
                return
            text = self.texts.get(os.path.abspath(path))
            if text is None:
                try:
                    if os.path.getsize(path) > SEARCH_MAX_FILE_SIZE:
                        continue
                    with open(path, encoding="utf-8", errors="replace") as fh:
                        text = fh.read()
                except OSError:
                    continue
            matches, occurrence = [], 0
            for number, line in enumerate(text.splitlines(), 1):
                folded = line.casefold()
                start = folded.find(needle)
                while start != -1:
                    matches.append((number, line.strip()[:200], occurrence))
                    occurrence += 1
                    start = folded.find(needle, start + len(needle))
            if matches:
                matches = matches[: SEARCH_MAX_RESULTS - total]
                total += len(matches)
                self.found.emit(self.generation, path, matches)


def outline_from_document(document):
    """Sumário da aba Visual: [(nível, título, nº do parágrafo)]."""
    return [
        (block.blockFormat().headingLevel(), block.text().strip(), block.blockNumber())
        for block in _iter_blocks(document)
        if block.blockFormat().headingLevel() and block.text().strip()
    ]


def outline_from_markdown(text):
    """Sumário da aba Markdown: [(nível, título, nº da linha)] (fora do código)."""
    entries, fence = [], None
    for number, line in enumerate(text.split("\n")):
        match = _FENCE_LINE_RE.match(line)
        if match and (fence is None or match.group(1)[0] == fence):
            fence = None if fence else match.group(1)[0]
            continue
        heading = None if fence else _ATX_HEADING_RE.match(line)
        if heading and heading.group(2).strip():
            entries.append((len(heading.group(1)), heading.group(2).strip(), number))
    return entries


# ---------------------------------------------------------------------- #
# Contador de palavras e modo foco
# ---------------------------------------------------------------------- #
READING_WORDS_PER_MINUTE = 200
# Chinês e japonês não separam palavras por espaço: cada ideograma/kana conta.
_CJK_CHAR_RE = re.compile(r"[\u3040-\u30ff\u3400-\u4dbf\u4e00-\u9fff\uf900-\ufaff]")
_WORD_RE = re.compile(r"[^\W_]+(?:['’-][^\W_]+)*")


def text_statistics(text):
    """(palavras, caracteres) do texto; caracteres sem as quebras de linha."""
    text = text.replace(_OBJECT_CHAR, "").replace(_PARAGRAPH_SEPARATOR_CHAR, "\n")
    ideograms = len(_CJK_CHAR_RE.findall(text))
    words = len(_WORD_RE.findall(_CJK_CHAR_RE.sub(" ", text))) + ideograms
    characters = len(text.replace("\n", "").replace(_LINE_SEPARATOR_CHAR, ""))
    return words, characters


def paint_focus_veil(widget, top, bottom):
    """Modo foco: esmaece o que está acima e abaixo do trecho atual."""
    veil = QColor(widget.palette().color(QPalette.ColorRole.Base))
    veil.setAlpha(170)
    painter = QPainter(widget.viewport())
    width, height = widget.viewport().width(), widget.viewport().height()
    if top > 0:
        painter.fillRect(QRectF(0, 0, width, top), veil)
    if bottom < height:
        painter.fillRect(QRectF(0, bottom, width, height - bottom), veil)
    painter.end()


class MarkdownTextEdit(QPlainTextEdit):
    """Editor da aba Markdown (texto puro), com o modo foco: o parágrafo do
    cursor (linhas seguidas sem linha em branco) fica em destaque."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self.focus_mode = False
        self.cursorPositionChanged.connect(self._refresh_focus)

    def set_focus_mode(self, enabled):
        self.focus_mode = bool(enabled)
        self.viewport().update()

    def _refresh_focus(self):
        if self.focus_mode:
            self.viewport().update()

    def paintEvent(self, event):
        super().paintEvent(event)
        if not self.focus_mode:
            return
        first = last = self.textCursor().block()
        if first.text().strip():
            while first.previous().isValid() and first.previous().text().strip():
                first = first.previous()
            while last.next().isValid() and last.next().text().strip():
                last = last.next()
        offset = self.contentOffset()
        top = self.blockBoundingGeometry(first).translated(offset).top()
        bottom = self.blockBoundingGeometry(last).translated(offset).bottom()
        paint_focus_veil(self, top - 2, bottom + 2)


class VisualTextEdit(QTextEdit):
    """Editor da aba Visual, com o comportamento de tabelas.

    * Tab / Shift+Tab navegam entre as células; Tab na última célula cria uma
      linha nova com o mesmo número de colunas;
    * Enter não quebra a linha dentro de uma célula: o formato de tabela do
      Markdown não tem quebra de linha na célula (a barra de status avisa);
    * colar / arrastar e soltar traz só o que o Markdown guarda (nas células,
      só texto numa linha com negrito, itálico e tachado);
    * modo "Desenhar tabela": o cursor vira um lápis; arrastar fora de uma
      tabela cria uma célula; dentro dela, arrastar na horizontal (eixo x)
      cria uma linha e na vertical (eixo y) cria uma coluna; um clique fora
      da tabela (ou Esc) encerra o modo;
    * menu de contexto com ações para excluir linha, coluna ou tabela.
    """

    drawModeChanged = pyqtSignal(bool)
    # Mudança no documento fora do texto (ex.: lista de abreviações).
    extrasChanged = pyqtSignal()
    # Avisos curtos para a barra de status (ex.: Enter sem efeito na célula).
    notice = pyqtSignal(str)

    def __init__(self, parent=None):
        super().__init__(parent)
        self._draw_mode = False
        # Traço em andamento: [início, fim] (coordenadas do viewport) e a
        # tabela sob o ponto inicial, medida uma única vez ao pressionar.
        self._stroke = None
        self._stroke_hit = None
        # Pasta do arquivo aberto (links e imagens relativos) e a função da
        # janela que salva o documento (pedida antes de inserir imagens num
        # documento ainda sem arquivo).
        self.base_dir = None
        self.save_handler = None
        self.document().documentLayout().documentSizeChanged.connect(
            self._fit_horizontal_scroll
        )
        # Blocos de código: cores (só exibição), fundo e a etiqueta com a
        # linguagem (no bloco do cursor e no que está sob o mouse).
        self.code_highlighter = CodeBlockHighlighter(self.document())
        # Abreviações do documento (*[HTML]: ...): sigla -> significado.
        self.abbreviations = {}
        # Modo foco: só o parágrafo (item, bloco de código, tabela) do cursor
        # fica em destaque; o resto é esmaecido na tela.
        self.focus_mode = False
        self.cursorPositionChanged.connect(self._refresh_focus)
        self._code_hover = None  # nº de um parágrafo do bloco sob o mouse
        self._code_caret = None  # identidade do bloco do cursor (ou None)
        self._code_chips = []  # [(retângulo no viewport, nº de um parágrafo)]
        self.cursorPositionChanged.connect(self._on_code_caret_moved)

    def resizeEvent(self, event):
        super().resizeEvent(event)
        self._fit_horizontal_scroll()

    def _fit_horizontal_scroll(self, *_):
        """Evita a barra de rolagem horizontal por 1-3 px de arredondamento.

        Com largura de 100%, o Qt às vezes arredonda as colunas da tabela para
        alguns pixels a mais que a área visível. O excesso cabe na margem do
        documento (a borda da tabela continua visível), então a barra só é
        exibida quando o conteúdo realmente não cabe (ex.: linhas longas de
        um bloco de código).
        """
        overflow = self.document().size().width() - self.viewport().width()
        tiny = 0 < overflow <= self.document().documentMargin()
        policy = (
            Qt.ScrollBarPolicy.ScrollBarAlwaysOff
            if tiny
            else Qt.ScrollBarPolicy.ScrollBarAsNeeded
        )
        if self.horizontalScrollBarPolicy() != policy:
            self.setHorizontalScrollBarPolicy(policy)

    # -------------------------------------------------------------- #
    # Documento
    # -------------------------------------------------------------- #
    def set_html_document(self, html):
        """Carrega o HTML gerado do Markdown, sem gerar passos de "desfazer".

        Remove as formatações sem equivalente no Markdown (vindas de HTML
        embutido no arquivo) e aplica o estilo às tabelas.
        """
        document = self.document()
        if self.base_dir:
            # Imagens com caminho relativo partem da pasta do arquivo.
            document.setBaseUrl(QUrl.fromLocalFile(self.base_dir + os.sep))
        # As cores dos blocos de código entram uma vez, no fim (colorir a
        # cada parágrafo marcado leria cada bloco várias vezes).
        self.code_highlighter.suspended = True
        try:
            self.setHtml(html)
            document.setUndoRedoEnabled(False)
            try:
                apply_block_marks(document, html)
                apply_code_marks(document, html)
                clean_loaded_document(document)
                for table in list(iter_tables(document)):
                    style_table(table)
                prepare_formulas(document)
            finally:
                document.setUndoRedoEnabled(True)
            self.set_abbreviations(abbreviations_from_html(html), rehighlight=False)
        finally:
            self.code_highlighter.suspended = False
        self.code_highlighter.rehighlight()

    def set_abbreviations(self, abbreviations, rehighlight=True):
        """Abreviações do documento: sublinhado pontilhado e dica na aba Visual."""
        self.abbreviations = dict(abbreviations)
        self.code_highlighter.abbreviations_re = abbreviations_regex(self.abbreviations)
        if rehighlight:
            self.code_highlighter.rehighlight()

    def abbreviation_at(self, pos):
        """(sigla, significado) da abreviação sob o ponto, ou None."""
        pattern = self.code_highlighter.abbreviations_re
        if pattern is None:
            return None
        cursor = self.cursorForPosition(pos)
        block = cursor.block()
        if block.blockFormat().nonBreakableLines():
            return None
        text = block.text()
        offset = len(text.encode("utf-16-le")[: 2 * cursor.positionInBlock()].decode("utf-16-le", "ignore"))
        for match in pattern.finditer(text):
            if match.start() <= offset <= match.end():
                return match.group(0), self.abbreviations.get(match.group(0), "")
        return None

    def edit_abbreviations(self):
        """Inserir → Abreviações...: edita a lista do documento."""
        dialog = AbbreviationsDialog(self.window(), self.abbreviations)
        if dialog.exec() != QDialog.DialogCode.Accepted:
            return
        values = dialog.values()
        if values != self.abbreviations:
            self.set_abbreviations(values)
            self.extrasChanged.emit()

    def insert_footnote(self):
        """Inserir → Nota de rodapé: o número no cursor e a nota no fim do
        documento, onde o cursor vai para escrever (um passo de desfazer)."""
        document = self.document()
        used = set()
        for block in _iter_blocks(document):
            used.add(footnote_label(block.blockFormat()))
            for fragment in _fragments(block):
                href = fragment.charFormat().anchorHref()
                if href.startswith(FOOTNOTE_HREF_PREFIX):
                    used.add(href[len(FOOTNOTE_HREF_PREFIX):])
        number = 1
        while str(number) in used:
            number += 1
        label = str(number)
        cursor = self.textCursor()
        cursor.beginEditBlock()
        cursor.setPosition(cursor.selectionEnd())
        cursor.insertText(label, footnote_reference_format(label))
        end = QTextCursor(document)
        end.movePosition(QTextCursor.MoveOperation.End)
        last = document.lastBlock()
        note = QTextBlockFormat()
        note.setProperty(FOOTNOTE_PROPERTY, label)
        if footnote_label(last.blockFormat()) and last.textList() is not None:
            end.insertBlock()  # mais uma nota na lista do fim
            end.setBlockCharFormat(QTextCharFormat())
            end.setCharFormat(QTextCharFormat())
        else:
            end.insertBlock(QTextBlockFormat(), QTextCharFormat())
            end.createList(QTextListFormat.Style.ListDecimal)
        end.mergeBlockFormat(note)
        cursor.endEditBlock()
        self.setTextCursor(end)
        self.ensureCursorVisible()

    def _definition_enter(self):
        """Enter num termo abre a definição dele; numa definição vazia, sai."""
        cursor = self.textCursor()
        block = cursor.block()
        role = definition_role(block.blockFormat())
        if not role or cursor.hasSelection():
            return False
        if not block.text().strip():
            fmt = block.blockFormat()
            fmt.clearProperty(DEFINITION_PROPERTY)
            fmt.setLeftMargin(0)
            cursor.setBlockFormat(fmt)
            return True
        if role == "dt" and cursor.atBlockEnd():
            fmt = QTextBlockFormat(block.blockFormat())
            fmt.setProperty(DEFINITION_PROPERTY, "dd")
            fmt.setLeftMargin(DEFINITION_INDENT)
            cursor.insertBlock(fmt)
            self.setTextCursor(cursor)
            return True
        return False

    def _paint_footnote_rule(self, painter, start, bottom):
        """Linha curta acima das notas de rodapé (só na tela, como na página)."""
        layout = self.document().documentLayout()
        block = start
        offset = self._scroll_offset()
        while block.isValid():
            rect = layout.blockBoundingRect(block)
            if rect.top() > bottom:
                break
            if footnote_label(block.blockFormat()) and not footnote_label(block.previous().blockFormat()):
                y = rect.top() - offset.y() - 6
                color = _mix(self.palette().color(QPalette.ColorRole.Text), self.palette().color(QPalette.ColorRole.Base), 0.35)
                painter.setPen(QPen(color, 1))
                painter.drawLine(QPointF(4 - offset.x(), y), QPointF(4 - offset.x() + self.viewport().width() * 0.3, y))
            block = block.next()

    def footnote_block(self, label):
        """Parágrafo da nota de rodapé com esse rótulo, ou None."""
        for block in _iter_blocks(self.document()):
            if footnote_label(block.blockFormat()) == label:
                return block
        return None

    def loadResource(self, kind, url):
        # Fórmulas: desenhadas na hora, na cor e no tamanho do texto.
        formula = formula_from_url(url.toString())
        if formula is not None and kind == QTextDocument.ResourceType.ImageResource.value:
            return self.formula_image(*formula)
        return super().loadResource(kind, url)

    def formula_image(self, tex, display, color=None, ratio=None):
        pixel_size, x_height = formula_metrics(self.document().defaultFont(), display)
        return render_formula(
            tex, display,
            color or self.palette().color(QPalette.ColorRole.Text),
            pixel_size,
            ratio or self.viewport().devicePixelRatioF(),
            x_height,
        )

    def refresh_formulas(self):
        """Redesenha as fórmulas (ex.: o tema mudou a cor do texto)."""
        document = self.document()
        names = set(formula_names(document))
        for name in names:
            document.addResource(
                QTextDocument.ResourceType.ImageResource.value, QUrl(name), self.formula_image(*formula_from_url(name))
            )
        if names:
            document.markContentsDirty(0, document.characterCount())

    def insert_formula(self, tex=None, display=False, cursor=None):
        """Inserir → Fórmula: na linha, no cursor; em bloco, num parágrafo
        centralizado só dela (um passo de desfazer)."""
        cursor = QTextCursor(cursor or self.textCursor())
        if cursor.blockFormat().nonBreakableLines():
            self.notice.emit(self.tr("Formulas cannot be placed inside a code block."))
            return False
        if tex is None:
            selected = cursor.selectedText().replace(_PARAGRAPH_SEPARATOR_CHAR, " ")
            dialog = FormulaDialog(self.window(), selected, False, renderer=self.formula_image)
            if dialog.exec() != QDialog.DialogCode.Accepted:
                return False
            tex, display = dialog.values()
        if not tex:
            return False
        if display and cursor.currentTable() is not None:
            display = False  # célula de tabela: uma linha só
        fmt = QTextImageFormat()
        fmt.setName(formula_url(tex, display))
        cursor.beginEditBlock()
        cursor.removeSelectedText()
        if display:
            if cursor.block().text().strip():
                cursor.movePosition(QTextCursor.MoveOperation.EndOfBlock)
                cursor.insertBlock(QTextBlockFormat(), QTextCharFormat())
            cursor.insertImage(fmt)
            block_fmt = cursor.blockFormat()
            block_fmt.setAlignment(Qt.AlignmentFlag.AlignHCenter)
            cursor.setBlockFormat(block_fmt)
        else:
            fmt.setVerticalAlignment(QTextCharFormat.VerticalAlignment.AlignMiddle)
            cursor.insertImage(fmt)
        cursor.endEditBlock()
        self.setTextCursor(cursor)
        return True

    def edit_formula(self, position):
        """Duplo clique (ou botão direito) numa fórmula: o diálogo com o LaTeX."""
        cursor = self._cursor_at(position)
        cursor.movePosition(QTextCursor.MoveOperation.NextCharacter, QTextCursor.MoveMode.KeepAnchor)
        fmt = cursor.charFormat()
        formula = formula_from_url(fmt.toImageFormat().name()) if fmt.isImageFormat() else None
        if formula is None:
            return
        dialog = FormulaDialog(self.window(), formula[0], formula[1], editing=True, renderer=self.formula_image)
        if dialog.exec() != QDialog.DialogCode.Accepted:
            return
        tex, display = dialog.values()
        if (tex, display) == formula or not tex:
            return
        cursor.beginEditBlock()
        if display == formula[1]:
            image = QTextImageFormat(fmt.toImageFormat())
            image.setName(formula_url(tex, display))
            cursor.setCharFormat(image)
        else:
            cursor.removeSelectedText()
            if not display:
                block_fmt = cursor.blockFormat()
                block_fmt.setAlignment(Qt.AlignmentFlag.AlignLeft)
                cursor.setBlockFormat(block_fmt)
            self.insert_formula(tex, display, cursor)
        cursor.endEditBlock()

    def annotated_html(self):
        """HTML do documento com o que o Markdown precisa e o Qt não exporta:
        linguagem e limites dos blocos de código, notas de rodapé, termos e
        definições, abreviações.

        As notas e definições são marcadas numa cópia do documento (pelo
        estado do parágrafo, que o Qt exporta), sem mexer no que está aberto.
        """
        document = self.document()
        marks = extended_block_marks(document)
        if marks:
            copy = document.clone()
            for block in _iter_blocks(copy):
                block.setUserState(-1)
            for index, (number, _value) in enumerate(marks):
                copy.findBlockByNumber(number).setUserState(_BLOCK_MARK_BASE + index)
            html = tag_block_marks(copy.toHtml(), [value for _number, value in marks])
        else:
            html = self.toHtml()
        html = annotate_code_html(html, code_block_marks(document.begin()))
        comment = abbreviations_comment(self.abbreviations)
        if comment:
            html = html.replace("</body>", comment + "</body>", 1)
        return html

    def insert_table(self, rows, columns):
        """Insere uma tabela na posição do cursor."""
        cursor = self.textCursor()
        cursor.clearSelection()
        current = cursor.currentTable()
        if current is not None:
            # O Markdown não tem tabelas aninhadas: insere logo após a atual.
            cursor.setPosition(outermost_table(current).lastPosition() + 1)
        cursor.beginEditBlock()
        table = cursor.insertTable(rows, columns)
        style_table(table)
        cursor.endEditBlock()
        self.setTextCursor(table.cellAt(0, 0).firstCursorPosition())
        self.setFocus()
        return table

    def delete_row(self, table, row):
        if table.rows() <= 1:
            remove_table(table)
            return
        cursor = self.textCursor()
        cursor.beginEditBlock()
        table.removeRows(row, 1)
        style_table(table)  # se era o cabeçalho, a próxima linha assume
        cursor.endEditBlock()

    def delete_column(self, table, column):
        if table.columns() <= 1:
            remove_table(table)
            return
        cursor = self.textCursor()
        cursor.beginEditBlock()
        table.removeColumns(column, 1)
        style_table(table)
        cursor.endEditBlock()

    def _insert_row(self, table, index):
        cursor = self.textCursor()
        cursor.beginEditBlock()
        if index >= table.rows():
            table.appendRows(1)
        else:
            table.insertRows(index, 1)
        style_table(table)
        cursor.endEditBlock()

    def _insert_column(self, table, index):
        cursor = self.textCursor()
        cursor.beginEditBlock()
        if index >= table.columns():
            table.appendColumns(1)
        else:
            table.insertColumns(index, 1)
        style_table(table)
        cursor.endEditBlock()

    def _place_cursor(self, table, row, column):
        row = min(max(row, 0), table.rows() - 1)
        column = min(max(column, 0), table.columns() - 1)
        self.setTextCursor(table.cellAt(row, column).firstCursorPosition())

    # -------------------------------------------------------------- #
    # Formatações de bloco (barra de ferramentas e formatação automática)
    # -------------------------------------------------------------- #
    def _cursor(self, cursor):
        return QTextCursor(cursor) if cursor is not None else self.textCursor()

    def apply_heading(self, level, cursor=None):
        """Transforma o(s) bloco(s) em título real (<h1>..<h6>).

        Usa ``setHeadingLevel`` (o Qt exporta a tag de título; só negrito e
        tamanho virariam apenas negrito no Markdown) e o mesmo visual dos
        títulos vindos do Markdown (negrito e tamanho relativo do Qt).
        """
        cursor = self._cursor(cursor)
        heading = _clean_char_format(QTextCharFormat(), level)
        sizes = (
            QTextFormat.Property.FontPointSize,
            QTextFormat.Property.FontPixelSize,
            QTextFormat.Property.FontSizeAdjustment,
            QTextFormat.Property.FontWeight,
        )
        first = self.document().findBlock(cursor.selectionStart())
        last = self.document().findBlock(cursor.selectionEnd())
        edit = QTextCursor(self.document())
        edit.beginEditBlock()
        block = first
        while block.isValid():
            block_fmt = block.blockFormat()
            block_fmt.setHeadingLevel(level)
            edit.setPosition(block.position())
            edit.setBlockFormat(block_fmt)
            # O tamanho/peso anterior sai; negrito, itálico etc. do texto ficam.
            for fragment in list(_fragments(block)):
                fmt = fragment.charFormat()
                for prop in sizes:
                    fmt.clearProperty(prop)
                fmt.merge(heading)
                _select(edit, fragment.position(), fragment.position() + fragment.length())
                edit.setCharFormat(fmt)
            block_char = block.charFormat()
            for prop in sizes:
                block_char.clearProperty(prop)
            block_char.merge(heading)
            edit.setPosition(block.position())
            edit.setBlockCharFormat(block_char)
            if block == last:
                break
            block = block.next()
        edit.endEditBlock()

    def make_list(self, numbered=False, start=1, cursor=None):
        """Lista com marcadores ou numerada (a numerada pode começar em ``start``)."""
        cursor = self._cursor(cursor)
        style = QTextListFormat.Style.ListDecimal if numbered else QTextListFormat.Style.ListDisc
        cursor.beginEditBlock()
        text_list = cursor.createList(style)
        if numbered and start != 1:
            list_fmt = text_list.format()
            list_fmt.setStart(start)
            text_list.setFormat(list_fmt)
        cursor.endEditBlock()

    def make_task(self, checked=False, cursor=None):
        """Item(ns) de tarefa: lista com caixa de seleção."""
        cursor = self._cursor(cursor)
        cursor.beginEditBlock()
        if cursor.currentList() is None:
            cursor.createList(QTextListFormat.Style.ListDisc)
        block_fmt = cursor.blockFormat()
        block_fmt.setMarker(
            QTextBlockFormat.MarkerType.Checked if checked else QTextBlockFormat.MarkerType.Unchecked
        )
        cursor.setBlockFormat(block_fmt)
        cursor.endEditBlock()

    def toggle_quote(self, cursor=None, on=None):
        """Aplica/remove citação (margens laterais) no(s) bloco(s)."""
        cursor = self._cursor(cursor)
        block_fmt = cursor.blockFormat()
        if on is None:
            on = block_fmt.leftMargin() < QUOTE_MARGIN
        block_fmt.setLeftMargin(QUOTE_MARGIN if on else 0)
        block_fmt.setRightMargin(QUOTE_MARGIN if on else 0)
        cursor.setBlockFormat(block_fmt)

    def make_code_block(self, cursor=None, language=None):
        """Bloco(s) de código: ``nonBreakableLines`` (o Qt exporta <pre>) e fonte
        monoespaçada; o texto digitado em seguida continua no bloco.

        Um bloco novo ganha identidade própria (não se junta ao vizinho ao
        salvar); ``language`` é o nome da cerca (```python).
        """
        cursor = self._cursor(cursor)
        cursor.beginEditBlock()
        block_fmt = cursor.blockFormat()
        if not block_fmt.nonBreakableLines():
            block_fmt.setNonBreakableLines(True)
            block_fmt.setProperty(CODE_BLOCK_ID_PROPERTY, new_code_block_id())
            block_fmt.clearProperty(CODE_LANGUAGE_PROPERTY)
        if language:
            block_fmt.setProperty(CODE_LANGUAGE_PROPERTY, language)
        cursor.setBlockFormat(block_fmt)
        char_fmt = QTextCharFormat()
        char_fmt.setFontFamilies(["monospace"])
        cursor.mergeBlockCharFormat(char_fmt)
        cursor.endEditBlock()
        if cursor.block() == self.textCursor().block():
            self.setCurrentCharFormat(char_fmt)

    # -------------------------------------------------------------- #
    # Teclado: navegação e quebra de linha nas células
    # -------------------------------------------------------------- #
    def keyPressEvent(self, event):
        key = event.key()
        mods = event.modifiers()
        if key == Qt.Key.Key_Escape and self._draw_mode:
            self.set_draw_mode(False)
            event.accept()
            return

        table = self.textCursor().currentTable()
        if table is not None:
            shift = bool(mods & Qt.KeyboardModifier.ShiftModifier)
            plain = not (
                mods
                & (
                    Qt.KeyboardModifier.ControlModifier
                    | Qt.KeyboardModifier.AltModifier
                    | Qt.KeyboardModifier.MetaModifier
                )
            )
            if plain and key == Qt.Key.Key_Tab and not shift:
                self._move_to_cell(table, forward=True)
                event.accept()
                return
            if plain and (key == Qt.Key.Key_Backtab or (key == Qt.Key.Key_Tab and shift)):
                self._move_to_cell(table, forward=False)
                event.accept()
                return
            if key in (Qt.Key.Key_Return, Qt.Key.Key_Enter):
                # Enter e Shift+Enter: o Markdown não tem quebra de linha
                # dentro de uma célula de tabela, então a tecla não tem efeito.
                self.notice.emit(
                    self.tr("Markdown tables do not allow line breaks inside a cell.")
                )
                event.accept()
                return
        no_modifier = not (
            mods
            & (
                Qt.KeyboardModifier.ShiftModifier
                | Qt.KeyboardModifier.ControlModifier
                | Qt.KeyboardModifier.AltModifier
                | Qt.KeyboardModifier.MetaModifier
            )
        )
        if key in (Qt.Key.Key_Return, Qt.Key.Key_Enter) and no_modifier and (
            self._definition_enter() or self._autoformat_enter()
        ):
            event.accept()
            return
        super().keyPressEvent(event)
        text = event.text()
        if text and text.isprintable() and not (
            mods & (Qt.KeyboardModifier.ControlModifier | Qt.KeyboardModifier.MetaModifier)
        ):
            self._autoformat_typed(text)

    # -------------------------------------------------------------- #
    # Formatação automática (Markdown digitado na aba Visual)
    # -------------------------------------------------------------- #
    def inputMethodEvent(self, event):
        # Teclas mortas (crase e til no ABNT2) e métodos de entrada entregam
        # o caractere composto por aqui, não por keyPressEvent.
        super().inputMethodEvent(event)
        if event.commitString() and not event.preeditString():
            self._autoformat_typed(event.commitString())

    def _autoformat_typed(self, text):
        """Depois de digitar: aplica a regra de bloco (espaço) ou de texto."""
        cursor = self.textCursor()
        if self.isReadOnly() or cursor.hasSelection():
            return
        if cursor.block().blockFormat().nonBreakableLines():
            return  # bloco de código: tudo é literal
        probe = QTextCursor(cursor)
        probe.movePosition(QTextCursor.MoveOperation.StartOfBlock, QTextCursor.MoveMode.KeepAnchor)
        prefix = probe.selectedText()
        last = text[-1]
        if last == " " and cursor.currentTable() is None and self._apply_block_rule(cursor, prefix):
            return
        if last in _AUTO_INLINE_RULES:
            self._apply_inline_rule(cursor, prefix, last)

    def _apply_block_rule(self, cursor, prefix):
        block = cursor.block()
        block_fmt = block.blockFormat()
        in_list = block.textList() is not None
        plain = not in_list and not block_fmt.headingLevel() and not _is_quote(block_fmt)
        for pattern, kind in _AUTO_BLOCK_RULES:
            match = pattern.match(prefix)
            if not match:
                continue
            allowed = {
                "heading": not in_list and not _is_quote(block_fmt),
                "bullet": plain,
                "numbered": plain,
                "quote": plain,
                "task": not block_fmt.headingLevel()
                and not _is_quote(block_fmt)
                and block_fmt.marker() == QTextBlockFormat.MarkerType.NoMarker,
                # ": " logo abaixo de um termo (parágrafo comum) ou de outra definição.
                "definition": plain
                and block.previous().isValid()
                and block.previous().textList() is None
                and not block.previous().blockFormat().headingLevel()
                and not block.previous().blockFormat().nonBreakableLines()
                and bool(block.previous().text().strip())
                and QTextCursor(block.previous()).currentTable() is None,
            }[kind]
            if not allowed:
                return False
            edit = QTextCursor(self.document())
            edit.beginEditBlock()
            _select(edit, block.position(), cursor.position())
            edit.removeSelectedText()
            if kind == "heading":
                self.apply_heading(len(match.group(1)), edit)
            elif kind == "bullet":
                self.make_list(numbered=False, cursor=edit)
            elif kind == "numbered":
                self.make_list(numbered=True, start=int(match.group(1)), cursor=edit)
            elif kind == "task":
                self.make_task(checked=match.group(1) in "xX", cursor=edit)
            elif kind == "definition":
                previous = QTextCursor(block.previous())
                if not definition_role(block.previous().blockFormat()):
                    term = previous.blockFormat()
                    term.setProperty(DEFINITION_PROPERTY, "dt")
                    previous.setBlockFormat(term)
                desc = edit.blockFormat()
                desc.setProperty(DEFINITION_PROPERTY, "dd")
                desc.setLeftMargin(DEFINITION_INDENT)
                edit.setBlockFormat(desc)
            else:
                self.toggle_quote(edit, on=True)
            edit.endEditBlock()
            # O que for digitado em seguida segue o formato do bloco.
            self.setCurrentCharFormat(self.textCursor().block().charFormat())
            return True
        return False

    def _apply_inline_rule(self, cursor, prefix, last):
        if _is_inline_code(cursor.charFormat()):
            return False  # digitando dentro de código inline
        if cursor.blockFormat().headingLevel() and last != ")":
            return False  # em títulos só links (o resto não é salvo no título)
        line = prefix.rsplit(_LINE_SEPARATOR_CHAR, 1)[-1]
        line_start = cursor.position() - _utf16_len(line)
        for pattern, kind, open_len in _AUTO_INLINE_RULES[last]:
            match = pattern.search(line)
            if not match:
                continue
            if kind != "code" and _inside_open_code(line[: match.start()]):
                return False
            start = line_start + _utf16_len(line[: match.start()])
            end = cursor.position()
            content_start = start + open_len
            if kind == "link":
                content_end = content_start + _utf16_len(match.group(1))
            else:
                content_end = end - open_len
            # O texto digitado depois continua com o formato de antes da marca.
            outer = QTextCursor(self.document())
            outer.setPosition(start)
            after = without_link(outer.charFormat())
            fmt = QTextCharFormat()
            if kind == "bold":
                fmt.setFontWeight(QFont.Weight.Bold)
            elif kind == "italic":
                fmt.setFontItalic(True)
            elif kind == "strike":
                fmt.setFontStrikeOut(True)
            elif kind == "code":
                fmt.setFontFamilies(["monospace"])
            elif kind == "mark":
                fmt = highlight_format()
            else:
                fmt = link_format(normalize_href(match.group(2)))
            edit = QTextCursor(self.document())
            edit.beginEditBlock()
            _select(edit, content_end, end)
            edit.removeSelectedText()
            _select(edit, start, content_start)
            edit.removeSelectedText()
            _select(edit, start, start + (content_end - content_start))
            edit.mergeCharFormat(fmt)
            edit.endEditBlock()
            self.setCurrentCharFormat(after)
            return True
        return False

    def _autoformat_enter(self):
        """Enter no fim de uma linha com ```, --- ou | A | B |: bloco de
        código, linha horizontal ou tabela (com essa linha de cabeçalho)."""
        cursor = self.textCursor()
        if self.isReadOnly() or cursor.hasSelection() or not cursor.atBlockEnd():
            return False
        block = cursor.block()
        block_fmt = block.blockFormat()
        if (
            cursor.currentTable() is not None
            or block_fmt.nonBreakableLines()
            or block.textList() is not None
            or block_fmt.headingLevel()
        ):
            return False
        text = block.text().strip()
        table_row = _AUTO_TABLE_ROW_RE.fullmatch(text)
        fence = _AUTO_CODE_FENCE_RE.fullmatch(text)
        if fence:
            kind = "code"
        elif _AUTO_RULER_RE.fullmatch(text):
            kind = "ruler"
        elif table_row:
            kind = "table"
        else:
            return False
        edit = QTextCursor(self.document())
        edit.beginEditBlock()
        _select(edit, block.position(), block.position() + block.length() - 1)
        edit.removeSelectedText()
        table = None
        if kind == "code":
            self.make_code_block(edit, language=clean_code_language(fence.group(1)))
        elif kind == "ruler":
            ruler = QTextBlockFormat(block_fmt)
            ruler.setProperty(
                QTextFormat.Property.BlockTrailingHorizontalRulerWidth,
                QTextLength(QTextLength.Type.PercentageLength, 100),
            )
            edit.setBlockFormat(ruler)
            edit.insertBlock(QTextBlockFormat(), QTextCharFormat())
        else:
            names = [
                cell.strip().replace("\\|", "|")
                for cell in re.split(r"(?<!\\)\|", table_row.group(1))
            ]
            table = edit.insertTable(2, len(names))
            for column, name in enumerate(names):
                if name:
                    table.cellAt(0, column).firstCursorPosition().insertText(name)
            style_table(table)
        edit.endEditBlock()
        if table is not None:
            self._place_cursor(table, 1, 0)
        elif kind == "ruler":
            self.setTextCursor(edit)
        return True

    def _move_to_cell(self, table, forward):
        cell = table.cellAt(self.textCursor())
        if not cell.isValid():
            return
        rows, columns = table.rows(), table.columns()
        step = 1 if forward else -1
        index = cell.row() * columns + cell.column()
        if forward:
            index += cell.columnSpan() - 1
        index += step
        while 0 <= index < rows * columns:
            row, col = divmod(index, columns)
            target = table.cellAt(row, col)
            if _is_cell_origin(target, row, col):
                self.setTextCursor(target.lastCursorPosition())
                return
            index += step
        if forward:
            # Tab na última célula: nova linha com o mesmo número de colunas.
            self._insert_row(table, table.rows())
            self._place_cursor(table, table.rows() - 1, 0)

    # -------------------------------------------------------------- #
    # Colar (e arrastar e soltar): só o que o Markdown guarda
    # -------------------------------------------------------------- #
    def canInsertFromMimeData(self, source):
        return bool(source.hasImage() or self._image_files_in(source)) or (
            super().canInsertFromMimeData(source)
        )

    def insertFromMimeData(self, source):
        files = self._image_files_in(source)
        image = None if files else self._clipboard_image(source)
        if files or image is not None:
            # Arquivos de imagem (Dolphin) ou imagem copiada (print, "Copiar
            # imagem" do navegador): vão para a pasta imagens/ do documento.
            self._insert_image_sources(image=image, files=files)
            return
        cursor = self.textCursor()
        table = cursor.currentTable()
        if table is not None:
            # Célula de tabela: só texto numa linha, com negrito, itálico e
            # tachado.
            header = table.cellAt(cursor).row() == 0
            self._insert_cell_runs(clean_cell_runs(source), header)
            return
        if cursor.blockFormat().nonBreakableLines():
            # Bloco de código: texto literal (tags HTML fazem parte do código).
            self.insertPlainText(source.text())
            return
        html = _mime_html(source)
        if html is None:
            text = source.text()
            if _HTML_TAG_RE.search(text):
                # Parece código HTML: tira as tags, decodifica entidades e
                # arruma os espaços (em HTML eles não contam).
                text = unescape_html(_strip_html_tags(text))
                text = "\n".join(
                    re.sub(r"[ \t]+", " ", line).strip() for line in text.split("\n")
                )
            self.insertPlainText(text)
            return

        document = QTextDocument()
        document.setHtml(html)
        apply_code_marks(document, html)  # cópia do próprio BrMark: mantém a linguagem
        sanitize_pasted_document(document, self.base_dir)
        first_format = document.begin().blockFormat()
        structural = bool(
            first_format.headingLevel()
            or first_format.nonBreakableLines()
            or _is_quote(first_format)
        )
        cursor.beginEditBlock()
        cursor.removeSelectedText()
        target = cursor.block()
        # O primeiro bloco colado se junta ao parágrafo do cursor. Num
        # parágrafo vazio ele leva junto o formato (título, citação, código);
        # num parágrafo com texto ele entra como texto comum.
        empty_target = target.length() == 1 and target.textList() is None
        if structural and not empty_target:
            _plain_first_block(document)
        start = cursor.position()
        cursor.insertFragment(QTextDocumentFragment(document))
        if structural and empty_target:
            fix = QTextCursor(self.document())
            fix.setPosition(start)
            fix.setBlockFormat(_clean_block_format(first_format, in_list=False))
        cursor.endEditBlock()
        self.setTextCursor(cursor)
        self.ensureCursorVisible()
        if next(iter_tables(document), None) is not None:
            # A lista de tabelas do documento só é atualizada ao fim do bloco
            # de edição da colagem; o estilo entra no mesmo passo de desfazer.
            cursor = self.textCursor()
            cursor.joinPreviousEditBlock()
            for table in list(iter_tables(self.document())):
                style_table(table)
            cursor.endEditBlock()

    def createMimeDataFromSelection(self):
        """Copiar/arrastar: o HTML leva a linguagem e os limites dos blocos de
        código (o Qt não exporta essas propriedades dos parágrafos)."""
        mime = super().createMimeDataFromSelection()
        cursor = self.textCursor()
        document = self.document()
        first = document.findBlock(cursor.selectionStart())
        last = document.findBlock(cursor.selectionEnd())
        marks = code_block_marks(first, last)
        if not marks or not mime.hasHtml():
            return mime
        html = mime.html()
        annotated = annotate_code_html(html, marks)
        if annotated == html:
            return mime
        copy = QMimeData()
        for kind in mime.formats():
            copy.setData(kind, mime.data(kind))
        copy.setHtml(annotated)
        return copy

    def _insert_cell_runs(self, runs, header):
        """Insere os trechos limpos na célula, num único passo de desfazer."""
        if not runs:
            return
        cursor = self.textCursor()
        cursor.beginEditBlock()
        for text, bold, italic, strike, href in runs:
            fmt = QTextCharFormat()
            # No cabeçalho o negrito é implícito (estilo da tabela).
            fmt.setFontWeight(QFont.Weight.Bold if bold or header else QFont.Weight.Normal)
            fmt.setFontItalic(italic)
            fmt.setFontStrikeOut(strike)
            if href:
                fmt.merge(link_format(href))
            cursor.insertText(text, fmt)
        cursor.endEditBlock()
        self.setTextCursor(cursor)
        self.ensureCursorVisible()

    # -------------------------------------------------------------- #
    # Links: [texto](endereço)
    # -------------------------------------------------------------- #
    def link_range(self, position):
        """(início, fim, endereço) do link que contém a posição, ou None."""
        spans = []
        for fragment in _fragments(self.document().findBlock(position)):
            fmt = fragment.charFormat()
            href = fmt.anchorHref() if fmt.isAnchor() else ""
            start, end = fragment.position(), fragment.position() + fragment.length()
            if spans and spans[-1][2] == href and spans[-1][1] == start:
                spans[-1][1] = end  # trechos vizinhos do mesmo link
            else:
                spans.append([start, end, href])
        for start, end, href in spans:
            if href and start <= position <= end:
                return start, end, href
        return None

    def edit_link(self):
        """Ctrl+K: cria um link ou edita o link sob o cursor."""
        cursor = self.textCursor()
        if cursor.hasComplexSelection() or _PARAGRAPH_SEPARATOR_CHAR in cursor.selectedText():
            self.notice.emit(self.tr("To create a link, select text within a single paragraph."))
            return
        existing = None
        if cursor.hasSelection():
            start, end = cursor.selectionStart(), cursor.selectionEnd()
            inside = self.link_range(start)
            if inside and inside[0] <= start and end <= inside[1]:
                existing = inside
        else:
            existing = self.link_range(cursor.position())
            start = end = cursor.position()
        if existing:
            start, end, href = existing
        else:
            href = ""
        selection = QTextCursor(self.document())
        _select(selection, start, end)
        text = selection.selectedText()

        dialog = LinkDialog(self.window(), text, href, editing=existing is not None)
        result = dialog.exec()
        if result == LinkDialog.REMOVE:
            self.remove_link(start, end)
            return
        if result != QDialog.DialogCode.Accepted:
            return
        new_text, new_href = dialog.values()
        self.apply_link(start, end, new_text, new_href)

    def apply_link(self, start, end, text, href):
        """Aplica o link ao trecho [start, end) (substituindo o texto se mudou)."""
        edit = QTextCursor(self.document())
        _select(edit, start, end)
        text = text or href
        edit.beginEditBlock()
        if start == end or edit.selectedText() != text:
            # Texto novo: herda negrito/itálico/tachado de onde está o cursor.
            base = without_link(self.currentCharFormat() if start == end else edit.charFormat())
            fmt = QTextCharFormat(base)
            fmt.merge(link_format(href))
            edit.insertText(text, fmt)
        else:
            # Mesmo texto: mantém a formatação dele e só aplica o link.
            base = without_link(edit.charFormat())
            edit.mergeCharFormat(link_format(href))
            edit.clearSelection()
        edit.endEditBlock()
        # O que for digitado em seguida não continua dentro do link.
        self.setTextCursor(edit)
        self.setCurrentCharFormat(base)
        self.setFocus()

    def remove_link(self, start, end):
        """Remove o link do trecho, mantendo o texto e a formatação dele."""
        edit = QTextCursor(self.document())
        edit.beginEditBlock()
        block = self.document().findBlock(start)
        for fragment in list(_fragments(block)):
            a = max(start, fragment.position())
            b = min(end, fragment.position() + fragment.length())
            if a < b and fragment.charFormat().isAnchor():
                _select(edit, a, b)
                edit.setCharFormat(without_link(fragment.charFormat()))
        edit.endEditBlock()

    def link_url(self, href):
        """URL para abrir o link (caminhos relativos partem da pasta do arquivo)."""
        url = QUrl(href)
        if url.isRelative() and url.path():
            base = self.base_dir or os.getcwd()
            local = QUrl.fromLocalFile(os.path.normpath(os.path.join(base, url.path())))
            if url.hasFragment():
                local.setFragment(url.fragment())
            return local
        return url

    def open_link(self, href):
        if href.startswith(FOOTNOTE_HREF_PREFIX):
            block = self.footnote_block(href[len(FOOTNOTE_HREF_PREFIX):])
            if block is not None:  # vai até a nota de rodapé
                self.setTextCursor(QTextCursor(block))
                self.ensureCursorVisible()
                return
        if href.startswith("#"):
            self.notice.emit(self.tr("Links to sections of this document cannot be opened from here."))
            return
        if not QDesktopServices.openUrl(self.link_url(href)):
            self.notice.emit(self.tr("Could not open the link: {link}").format(link=href))

    def viewportEvent(self, event):
        if event.type() == QEvent.Type.Leave:
            self._set_code_hover(None)
        # Dica ao passar o mouse sobre um link: o endereço e como abri-lo.
        if event.type() == QEvent.Type.ToolTip and not self._draw_mode:
            if self._code_chip_at(event.pos()) is not None:
                QToolTip.showText(
                    event.globalPos(), self.tr("Code block language — click to change"), self.viewport()
                )
                return True
            if self._task_block_at(event.pos()) is not None:
                QToolTip.showText(
                    event.globalPos(), self.tr("Click to check or uncheck the task"), self.viewport()
                )
                return True
            href = self.anchorAt(event.pos())
            note = (
                self.footnote_block(href[len(FOOTNOTE_HREF_PREFIX):])
                if href.startswith(FOOTNOTE_HREF_PREFIX)
                else None
            )
            abbreviation = None if href else self.abbreviation_at(event.pos())
            if note is not None:
                # Referência de nota: o texto da nota.
                QToolTip.showText(event.globalPos(), note.text() or "…", self.viewport())
            elif abbreviation is not None:
                QToolTip.showText(event.globalPos(), f"{abbreviation[0]}: {abbreviation[1]}", self.viewport())
            elif href:
                QToolTip.showText(
                    event.globalPos(),
                    self.tr("{link}\nCtrl+click to open").format(link=href),
                    self.viewport(),
                )
            else:
                QToolTip.hideText()
            return True
        return super().viewportEvent(event)

    def _update_link_cursor(self, pos, modifiers):
        """Mãozinha sobre caixas de tarefa e sobre links (com Ctrl).

        Aplicado a cada movimento do mouse: o Qt também troca o cursor sobre
        itens de tarefa, mas na posição errada (dentro do texto do item).
        """
        clickable = (
            self._task_block_at(pos) is not None
            or self._code_chip_at(pos) is not None
            or bool(modifiers & Qt.KeyboardModifier.ControlModifier and self.anchorAt(pos))
        )
        shape = Qt.CursorShape.PointingHandCursor if clickable else Qt.CursorShape.IBeamCursor
        if self.viewport().cursor().shape() != shape:
            self.viewport().setCursor(QCursor(shape))

    # -------------------------------------------------------------- #
    # Imagens: ![descrição](imagens/arquivo.png)
    # -------------------------------------------------------------- #
    @property
    def base_dir(self):
        return self._base_dir

    @base_dir.setter
    def base_dir(self, value):
        self._base_dir = value
        if value:
            # Imagens com caminho relativo partem da pasta do arquivo.
            self.document().setBaseUrl(QUrl.fromLocalFile(os.path.join(value, "")))

    def _image_files_in(self, source):
        """Arquivos de imagem locais (arrastados/copiados no Dolphin), ou []."""
        if not source.hasUrls():
            return []
        urls = source.urls()
        paths = [url.toLocalFile() for url in urls if url.isLocalFile()]
        if len(paths) == len(urls) and all(is_image_file(path) for path in paths):
            return paths
        return []

    def _clipboard_image(self, source):
        """A imagem copiada (print, "Copiar imagem"), se o conteúdo for só ela."""
        if not source.hasImage():
            return None
        html = _mime_html(source)
        if html and unescape_html(re.sub(r"<[^>]*>", "", html)).strip():
            return None  # trecho com texto (e imagem): colagem normal
        image = source.imageData()
        if isinstance(image, QPixmap):
            image = image.toImage()
        return image if isinstance(image, QImage) and not image.isNull() else None

    def _can_place_image(self, cursor):
        if cursor.currentTable() is not None:
            self.notice.emit(self.tr("Images cannot be placed inside table cells."))
            return False
        if cursor.blockFormat().nonBreakableLines():
            self.notice.emit(self.tr("Images cannot be placed inside a code block."))
            return False
        return True

    def _ensure_saved_for_images(self):
        """Documento novo: as imagens precisam de uma pasta; pede para salvar."""
        if self.base_dir:
            return True
        box = QMessageBox(self.window())
        box.setIcon(QMessageBox.Icon.Question)
        box.setWindowTitle(self.tr("Save the document"))
        box.setText(self.tr("To insert images, save the document first."))
        box.setInformativeText(
            self.tr('Images are kept in the "{folder}" folder, next to the .md file. Save now?').format(
                folder=images_dir_name()
            )
        )
        save = box.addButton(self.tr("Save"), QMessageBox.ButtonRole.AcceptRole)
        box.addButton(self.tr("Cancel"), QMessageBox.ButtonRole.RejectRole)
        box.setDefaultButton(save)
        box.exec()
        if box.clickedButton() is not save or self.save_handler is None:
            return False
        return bool(self.save_handler()) and bool(self.base_dir)

    def _images_folder(self):
        folder = os.path.join(self.base_dir, images_dir_name())
        os.makedirs(folder, exist_ok=True)
        return folder

    def _store_clipboard_image(self, image):
        """Grava a imagem colada como PNG em imagens/ (nome com data e hora)."""
        prefix = self.tr("screenshot")
        name = datetime.now().strftime(f"{prefix}-%Y-%m-%d-%H%M%S.png")
        path = _unique_path(self._images_folder(), name)
        if not image.save(path, "PNG"):
            raise OSError(self.tr("Could not save the image to {path}").format(path=path))
        return path

    def _store_image_file(self, source_path):
        """Arquivo já na pasta do documento: usado onde está; senão, copiado
        para imagens/ (o documento continua funcionando se a pasta for movida)."""
        if _is_inside(source_path, self.base_dir):
            return source_path
        folder = self._images_folder()
        name = _safe_file_name(source_path)
        existing = os.path.join(folder, name)
        if os.path.isfile(existing) and filecmp.cmp(existing, source_path, shallow=False):
            return existing  # a mesma imagem já foi trazida antes
        target = _unique_path(folder, name)
        shutil.copy2(source_path, target)
        return target

    def insert_images(self, paths):
        """Insere as imagens (caminhos relativos à pasta do documento)."""
        cursor = self.textCursor()
        cursor.beginEditBlock()
        cursor.removeSelectedText()
        for index, path in enumerate(paths):
            if index:
                cursor.insertText(" ")
            relative = os.path.relpath(path, self.base_dir).replace(os.sep, "/")
            cursor.insertImage(image_format(relative))
        cursor.endEditBlock()
        self.setTextCursor(cursor)
        self.ensureCursorVisible()

    def _insert_image_sources(self, image=None, files=()):
        if not self._can_place_image(self.textCursor()) or not self._ensure_saved_for_images():
            return
        try:
            if image is not None:
                paths = [self._store_clipboard_image(image)]
            else:
                paths = [self._store_image_file(path) for path in files]
        except OSError as exc:
            QMessageBox.critical(self.window(), self.tr("Error inserting image"), str(exc))
            return
        self.insert_images(paths)

    def insert_image_from_file(self):
        """Botão Inserir imagem: escolhe arquivo(s) de imagem."""
        if not self._can_place_image(self.textCursor()):
            return
        patterns = " ".join(
            f"*.{bytes(f).decode()}" for f in QImageReader.supportedImageFormats()
        )
        paths, _ = QFileDialog.getOpenFileNames(
            self.window(), self.tr("Insert Image"), self.base_dir or os.path.expanduser("~"),
            self.tr("Images ({patterns})").format(patterns=patterns) + ";;" + self.tr("All files (*)"),
        )
        paths = [path for path in paths if is_image_file(path)]
        if paths:
            self._insert_image_sources(files=paths)

    def _image_at(self, pos):
        """(posição, formato) da imagem sob o ponto do viewport, ou None."""
        cursor = self.cursorForPosition(pos)
        for position in (cursor.position(), cursor.position() - 1):
            if position < 0:
                continue
            probe = QTextCursor(self.document())
            probe.setPosition(position)
            probe.movePosition(QTextCursor.MoveOperation.NextCharacter, QTextCursor.MoveMode.KeepAnchor)
            fmt = probe.charFormat()
            if not fmt.isImageFormat():
                continue
            before = self.cursorRect(self._cursor_at(position))
            after = self.cursorRect(self._cursor_at(position + 1))
            if before.left() <= pos.x() <= max(after.left(), before.left() + 1) and (
                before.top() <= pos.y() <= before.bottom()
            ):
                return position, fmt.toImageFormat()
        return None

    def _cursor_at(self, position):
        cursor = QTextCursor(self.document())
        cursor.setPosition(position)
        return cursor

    def edit_image_description(self, position):
        """Texto alternativo da imagem (o "descrição" de ![descrição](...))."""
        cursor = self._cursor_at(position)
        cursor.movePosition(QTextCursor.MoveOperation.NextCharacter, QTextCursor.MoveMode.KeepAnchor)
        fmt = cursor.charFormat().toImageFormat()
        dialog = QInputDialog(self.window())
        dialog.setWindowTitle(self.tr("Image Description"))
        dialog.setLabelText(
            self.tr(
                "Alternative text (read by screen readers and shown\n"
                "when the image cannot be displayed):"
            )
        )
        dialog.setTextValue(fmt.stringProperty(QTextFormat.Property.ImageAltText))
        dialog.setOkButtonText(self.tr("OK"))
        dialog.setCancelButtonText(self.tr("Cancel"))
        if dialog.exec() != QDialog.DialogCode.Accepted:
            return
        new = QTextImageFormat(fmt)
        new.setProperty(QTextFormat.Property.ImageAltText, dialog.textValue().strip())
        cursor.setCharFormat(new)

    def remove_image(self, position):
        """Tira a imagem do documento (o arquivo no disco não é apagado)."""
        cursor = self._cursor_at(position)
        cursor.movePosition(QTextCursor.MoveOperation.NextCharacter, QTextCursor.MoveMode.KeepAnchor)
        cursor.removeSelectedText()

    # -------------------------------------------------------------- #
    # Menu de contexto
    # -------------------------------------------------------------- #
    def contextMenuEvent(self, event):
        # O menu padrão espera a posição em coordenadas do documento.
        menu = self.createStandardContextMenu(
            (QPointF(event.pos()) + self._scroll_offset()).toPoint()
        )
        cursor = self.cursorForPosition(event.pos())
        image = self._image_at(event.pos())
        if image is not None and not self.isReadOnly():
            position, image_fmt = image
            menu.addSeparator()
            if formula_from_url(image_fmt.name()) is not None:
                entries = (
                    ("edit-rename", self.tr("Edit Formula..."), lambda: self.edit_formula(position)),
                    ("edit-delete", self.tr("Remove Formula"), lambda: self.remove_image(position)),
                )
            else:
                entries = (
                    ("edit-rename", self.tr("Image Description..."), lambda: self.edit_image_description(position)),
                    ("document-open", self.tr("Open Image"), lambda: self.open_link(image_fmt.name())),
                    ("edit-delete", self.tr("Remove Image"), lambda: self.remove_image(position)),
                )
            for icon, text, slot in entries:
                action = menu.addAction(QIcon.fromTheme(icon), text)
                action.triggered.connect(slot)
        link = self.link_range(cursor.position()) if self.anchorAt(event.pos()) else None
        if link is not None and not self.isReadOnly():
            start, end, href = link
            menu.addSeparator()

            def edit_this_link():
                selection = QTextCursor(self.document())
                _select(selection, start, end)
                self.setTextCursor(selection)
                self.edit_link()

            entries = (
                ("insert-link", self.tr("Edit Link..."), edit_this_link),
                ("internet-web-browser", self.tr("Open Link"), lambda: self.open_link(href)),
                ("remove-link", self.tr("Remove Link"), lambda: self.remove_link(start, end)),
            )
            for icon, text, slot in entries:
                action = menu.addAction(QIcon.fromTheme(icon), text)
                action.triggered.connect(slot)
        table = cursor.currentTable()
        if table is not None and not self.isReadOnly():
            cell = table.cellAt(cursor)
            row, column = cell.row(), cell.column()
            menu.addSeparator()
            align_menu = menu.addMenu(QIcon.fromTheme("format-justify-center"), self.tr("Column Alignment"))
            for icon, text, kind in (
                ("format-justify-left", self.tr("Left"), "left"),
                ("format-justify-center", self.tr("Center"), "center"),
                ("format-justify-right", self.tr("Right"), "right"),
            ):
                action = align_menu.addAction(QIcon.fromTheme(icon), text)
                action.triggered.connect(lambda _checked=False, k=kind: self.align_column(table, column, k))
            entries = (
                ("edit-table-delete-row", self.tr("Delete Row"), lambda: self.delete_row(table, row)),
                (
                    "edit-table-delete-column",
                    self.tr("Delete Column"),
                    lambda: self.delete_column(table, column),
                ),
                ("edit-delete", self.tr("Delete Table"), lambda: remove_table(table)),
            )
            for icon, text, slot in entries:
                action = menu.addAction(QIcon.fromTheme(icon), text)
                action.triggered.connect(slot)
        if cursor.block().blockFormat().nonBreakableLines() and not self.isReadOnly():
            number = cursor.block().blockNumber()
            menu.addSeparator()
            action = menu.addAction(duotone_icon("code"), self.tr("Code Block Language..."))
            action.triggered.connect(
                lambda: self.edit_code_language(self.document().findBlockByNumber(number))
            )
        menu.exec(event.globalPos())
        menu.deleteLater()

    # -------------------------------------------------------------- #
    # Blocos de código: linguagem, fundo e etiqueta
    # -------------------------------------------------------------- #
    def edit_code_language(self, block):
        """Diálogo "Linguagem do bloco de código" (um passo de desfazer)."""
        if self.isReadOnly() or not block.isValid() or not block.blockFormat().nonBreakableLines():
            return
        dialog = CodeLanguageDialog(self.window(), code_language(block.blockFormat()))
        if dialog.exec() != QDialog.DialogCode.Accepted:
            return
        self.set_code_language(block, dialog.language())

    def set_code_language(self, block, language):
        """Troca a linguagem de todos os parágrafos do bloco de código."""
        first, last = code_block_range(block)
        cursor = QTextCursor(self.document())
        cursor.beginEditBlock()
        current = first
        while True:
            fmt = current.blockFormat()
            if language:
                fmt.setProperty(CODE_LANGUAGE_PROPERTY, language)
            else:
                fmt.clearProperty(CODE_LANGUAGE_PROPERTY)
            cursor.setPosition(current.position())
            cursor.setBlockFormat(fmt)
            if current == last:
                break
            current = current.next()
        cursor.endEditBlock()
        if language and code_highlighting_available() and code_lexer(language) is None:
            self.notice.emit(
                self.tr('No colors available for "{language}"; the name is still saved in the file.').format(
                    language=language
                )
            )
        self.viewport().update()

    def set_focus_mode(self, enabled):
        self.focus_mode = bool(enabled)
        self.viewport().update()

    def _refresh_focus(self):
        if self.focus_mode:
            self.viewport().update()

    def set_highlight(self, cursor, on):
        """Aplica ou tira o marca-texto da seleção (ou da palavra do cursor)."""
        if not cursor.hasSelection():
            cursor.select(QTextCursor.SelectionType.WordUnderCursor)
        if on:
            cursor.mergeCharFormat(highlight_format())
            self.mergeCurrentCharFormat(highlight_format())
            return
        start, end = cursor.selectionStart(), cursor.selectionEnd()
        edit = QTextCursor(self.document())
        edit.beginEditBlock()
        block = self.document().findBlock(start)
        while block.isValid() and block.position() <= end:
            for fragment in list(_fragments(block)):
                left = max(start, fragment.position())
                right = min(end, fragment.position() + fragment.length())
                if left < right and is_highlight(fragment.charFormat()):
                    _select(edit, left, right)
                    edit.setCharFormat(without_highlight(fragment.charFormat()))
            block = block.next()
        edit.endEditBlock()
        self.setCurrentCharFormat(without_highlight(self.currentCharFormat()))

    def _focus_rect(self):
        """Trecho em destaque no modo foco (coordenadas do documento): o
        parágrafo do cursor, o bloco de código inteiro ou a tabela inteira."""
        cursor = self.textCursor()
        document = self.document()
        first = last = cursor.block()
        table = cursor.currentTable()
        if table is not None:
            table = outermost_table(table)
            first = document.findBlock(table.firstPosition())
            last = document.findBlock(table.lastPosition())
        elif first.blockFormat().nonBreakableLines():
            first, last = code_block_range(first, limit=5000) or (first, last)
        layout = document.documentLayout()
        return layout.blockBoundingRect(first).united(layout.blockBoundingRect(last))

    def align_column(self, table, column, alignment):
        """Alinha a coluna inteira (vira :---, :---: ou ---: no Markdown)."""
        flag = {
            "left": Qt.AlignmentFlag.AlignLeft,
            "center": Qt.AlignmentFlag.AlignHCenter,
            "right": Qt.AlignmentFlag.AlignRight,
        }[alignment]
        cursor = QTextCursor(self.document())
        cursor.beginEditBlock()
        for row in range(table.rows()):
            cell = table.cellAt(row, column)
            if not _is_cell_origin(cell, row, column):
                continue
            for block in _cell_blocks(cell):
                fmt = QTextBlockFormat()
                fmt.setAlignment(flag)
                cursor.setPosition(block.position())
                cursor.mergeBlockFormat(fmt)
        cursor.endEditBlock()

    def _on_code_caret_moved(self):
        fmt = self.textCursor().blockFormat()
        caret = code_block_id(fmt) if fmt.nonBreakableLines() else None
        if caret != self._code_caret:
            self._code_caret = caret
            self.viewport().update()

    def _set_code_hover(self, pos):
        block = self.cursorForPosition(pos).block() if pos is not None else None
        number = (
            block.blockNumber()
            if block is not None and block.blockFormat().nonBreakableLines()
            else None
        )
        if number != self._code_hover:
            self._code_hover = number
            self.viewport().update()

    def _code_chip_at(self, pos):
        """Parágrafo do bloco cuja etiqueta de linguagem está sob o ponto."""
        for rect, number in self._code_chips:
            if rect.contains(QPointF(pos)):
                return self.document().findBlockByNumber(number)
        return None

    def _visible_code_rects(self):
        """Blocos de código visíveis, em coordenadas do viewport."""
        offset = self._scroll_offset()
        start = self.cursorForPosition(QPoint(0, 0)).block()
        right = self.document().textWidth() - self.document().documentMargin()
        rects = code_block_rects(
            self.document(), start, offset.y() + self.viewport().height(), right
        )
        return [(rect.translated(-offset), code_id, first, last) for rect, code_id, first, last in rects]

    def _paint_code_chips(self, painter, rects):
        """Etiqueta com a linguagem no canto do bloco do cursor e do mouse."""
        self._code_chips = []
        caret = self.textCursor().block().blockNumber() if self._code_caret is not None else None
        palette = self.palette()
        base = palette.color(QPalette.ColorRole.Base)
        text_color = palette.color(QPalette.ColorRole.Text)
        font = QFont(self.font())
        font.setPointSizeF(max(font.pointSizeF() * 0.85, 6))
        metrics = QFontMetricsF(font)
        for rect, _code_id, first, last in rects:
            active = [n for n in (caret, self._code_hover) if n is not None and first <= n <= last]
            if not active:
                continue
            block = self.document().findBlockByNumber(active[0])
            language = code_language(block.blockFormat())
            label = language or self.tr("language")
            width = metrics.horizontalAdvance(label) + 12
            height = metrics.height() + 4
            right = min(rect.right(), self.viewport().width()) - 4
            top = max(rect.top(), 0) + 3
            if top + height > rect.bottom() - 1:
                top = rect.bottom() - height - 1
            chip = QRectF(right - width, top, width, height)
            painter.save()
            painter.setRenderHint(QPainter.RenderHint.Antialiasing)
            painter.setPen(QPen(_mix(text_color, base, 0.25), 1))
            painter.setBrush(base)
            painter.drawRoundedRect(chip.adjusted(0.5, 0.5, -0.5, -0.5), 3, 3)
            chip_font = QFont(font)
            chip_font.setItalic(not language)
            painter.setFont(chip_font)
            painter.setPen(_mix(text_color, base, 0.8 if language else 0.5))
            painter.drawText(chip, int(Qt.AlignmentFlag.AlignCenter), label)
            painter.restore()
            self._code_chips.append((chip, active[0]))

    # -------------------------------------------------------------- #
    # Modo "Desenhar tabela"
    # -------------------------------------------------------------- #
    def is_draw_mode(self):
        return self._draw_mode

    def set_draw_mode(self, enabled):
        enabled = bool(enabled)
        if enabled == self._draw_mode:
            return
        self._draw_mode = enabled
        self._stroke = None
        self._stroke_hit = None
        self.viewport().setCursor(
            pencil_cursor() if enabled else QCursor(Qt.CursorShape.IBeamCursor)
        )
        self.viewport().update()
        self.drawModeChanged.emit(enabled)

    def _release_without_qt_task_toggle(self, event):
        """Repassa o soltar do mouse ao Qt sem a alternância de tarefa dele.

        O QTextEdit (Qt 6.8 a 6.11) tem uma alternância de tarefa embutida que
        calcula a posição da caixa errado (soma o recuo da lista duas vezes):
        um clique uns 40 px dentro do texto do item marca/desmarca a tarefa.
        Se isso acontecer, a mudança é desfeita na hora, sem sinais (o
        documento não é marcado como alterado). A caixa de verdade é tratada
        em mousePressEvent.
        """
        block = self.cursorForPosition(event.position().toPoint()).block()
        marker = block.blockFormat().marker() if block.isValid() else None
        if marker in (None, QTextBlockFormat.MarkerType.NoMarker):
            super().mouseReleaseEvent(event)
            return
        position = self.textCursor().position()
        self.blockSignals(True)
        try:
            super().mouseReleaseEvent(event)
            if block.blockFormat().marker() != marker:
                self.document().undo()
        finally:
            self.blockSignals(False)
        if self.textCursor().position() != position:
            self.cursorPositionChanged.emit()

    def _task_block_at(self, pos):
        """Item de tarefa cuja caixa de seleção está sob o ponto, ou None.

        A caixa é desenhada pelo Qt à esquerda do texto do item, na altura da
        primeira linha.
        """
        block = self.cursorForPosition(pos).block()
        if (
            not block.isValid()
            or block.blockFormat().marker() == QTextBlockFormat.MarkerType.NoMarker
        ):
            return None
        rect = self.document().documentLayout().blockBoundingRect(block)
        line = block.layout().lineAt(0)
        height = line.height() if line.isValid() else rect.height()
        point = QPointF(pos) + self._scroll_offset()
        if (
            rect.top() <= point.y() <= rect.top() + height
            and rect.left() - 1.8 * height <= point.x() <= rect.left() + 1
        ):
            return block
        return None

    def toggle_task(self, block):
        """Marca/desmarca o item de tarefa (um passo de desfazer)."""
        fmt = block.blockFormat()
        checked = fmt.marker() == QTextBlockFormat.MarkerType.Checked
        fmt.setMarker(
            QTextBlockFormat.MarkerType.Unchecked
            if checked
            else QTextBlockFormat.MarkerType.Checked
        )
        QTextCursor(block).setBlockFormat(fmt)

    def mousePressEvent(self, event):
        if not self._draw_mode:
            if event.button() == Qt.MouseButton.LeftButton and not self.isReadOnly():
                chip = self._code_chip_at(event.position().toPoint())
                if chip is not None:
                    # Clique na etiqueta: escolher a linguagem do bloco.
                    self.edit_code_language(chip)
                    event.accept()
                    return
            if event.button() == Qt.MouseButton.LeftButton:
                block = self._task_block_at(event.position().toPoint())
                if block is not None:
                    # Clique na caixa da tarefa: marca/desmarca.
                    self.toggle_task(block)
                    event.accept()
                    return
            if (
                event.button() == Qt.MouseButton.LeftButton
                and event.modifiers() & Qt.KeyboardModifier.ControlModifier
            ):
                href = self.anchorAt(event.position().toPoint())
                if href:
                    # Ctrl+clique abre o link (clique simples continua editando).
                    self.open_link(href)
                    event.accept()
                    return
            super().mousePressEvent(event)
            return
        if event.button() == Qt.MouseButton.LeftButton:
            point = event.position().toPoint()
            self._stroke = [point, point]
            self._stroke_hit = self._table_at(point)
        event.accept()

    def mouseMoveEvent(self, event):
        if not self._draw_mode:
            super().mouseMoveEvent(event)
            self._set_code_hover(event.position().toPoint())
            self._update_link_cursor(event.position().toPoint(), event.modifiers())
            return
        if self._stroke is not None:
            self._stroke[1] = event.position().toPoint()
            self.viewport().update()
        event.accept()

    def mouseReleaseEvent(self, event):
        if not self._draw_mode:
            self._release_without_qt_task_toggle(event)
            return
        if self._stroke is not None and event.button() == Qt.MouseButton.LeftButton:
            start, end = self._stroke[0], event.position().toPoint()
            hit = self._stroke_hit
            self._stroke = None
            self._stroke_hit = None
            self.viewport().update()
            if (end - start).manhattanLength() < QApplication.startDragDistance():
                self._draw_click(start, hit)
            else:
                self._draw_stroke(start, end, hit)
        event.accept()

    def mouseDoubleClickEvent(self, event):
        if self._draw_mode:
            event.accept()
            return
        image = self._image_at(event.position().toPoint())
        if image is not None and formula_from_url(image[1].name()) is not None and not self.isReadOnly():
            self.edit_formula(image[0])  # duplo clique na fórmula: editar
            event.accept()
            return
        block = self._task_block_at(event.position().toPoint())
        if block is not None:
            # Como numa caixa de seleção comum: o 2º clique alterna de novo
            # (e não seleciona a palavra ao lado).
            self.toggle_task(block)
            event.accept()
            return
        super().mouseDoubleClickEvent(event)

    def _scroll_offset(self):
        return QPointF(self.horizontalScrollBar().value(), self.verticalScrollBar().value())

    def _table_at(self, point):
        """(tabela, bordas das linhas, bordas das colunas) sob o ponto, ou None."""
        doc_point = QPointF(point) + self._scroll_offset()
        tolerance = 3
        for table in iter_tables(self.document(), nested=False):
            row_edges, col_edges = self._table_edges(table)
            if (
                row_edges[0] - tolerance <= doc_point.y() <= row_edges[-1] + tolerance
                and col_edges[0] - tolerance <= doc_point.x() <= col_edges[-1] + tolerance
            ):
                return table, row_edges, col_edges
        return None

    def _table_edges(self, table):
        """Bordas (coordenadas do documento) das linhas e colunas da tabela.

        Medidas a partir das células: para tabelas, o frameBoundingRect do Qt
        vem deslocado pela posição da primeira célula.
        """
        layout = self.document().documentLayout()
        rows, columns = table.rows(), table.columns()
        tops, bottoms = [math.inf] * rows, [-math.inf] * rows
        lefts, rights = [math.inf] * columns, [-math.inf] * columns
        for row in range(rows):
            for col in range(columns):
                cell = table.cellAt(row, col)
                if not _is_cell_origin(cell, row, col):
                    continue
                first = layout.blockBoundingRect(cell.firstCursorPosition().block())
                last = layout.blockBoundingRect(cell.lastCursorPosition().block())
                last_row = row + cell.rowSpan() - 1
                last_col = col + cell.columnSpan() - 1
                tops[row] = min(tops[row], first.top())
                bottoms[last_row] = max(bottoms[last_row], last.bottom())
                lefts[col] = min(lefts[col], first.left())
                rights[last_col] = max(rights[last_col], first.right())
        # Do conteúdo das células até a borda: espaçamento interno + borda.
        inset = TABLE_CELL_PADDING + table.format().border()
        outer = (tops[0], bottoms[-1], lefts[0], rights[-1])
        if any(math.isinf(value) for value in outer):
            rect = layout.frameBoundingRect(table)
            top, bottom, left, right = rect.top(), rect.bottom(), rect.left(), rect.right()
        else:
            top, bottom = tops[0] - inset, bottoms[-1] + inset
            left, right = lefts[0] - inset, rights[-1] + inset
        return (
            _split_edges(top, bottom, tops, bottoms),
            _split_edges(left, right, lefts, rights),
        )

    def _stroke_plan(self, start, end, hit):
        """O que o traço fará: criar uma célula, uma linha ou uma coluna."""
        if hit is None:
            return {"kind": "cell", "rect": QRectF(QPointF(start), QPointF(end)).normalized()}
        table, row_edges, col_edges = hit
        offset = self._scroll_offset()
        p0, p1 = QPointF(start) + offset, QPointF(end) + offset
        if abs(p1.x() - p0.x()) >= abs(p1.y() - p0.y()):
            # Traço no eixo x: divide a célula na horizontal -> nova linha.
            y = (p0.y() + p1.y()) / 2
            band = _band_index(row_edges, y)
            index = band if y < (row_edges[band] + row_edges[band + 1]) / 2 else band + 1
            index = max(index, 1)  # o cabeçalho continua sendo a primeira linha
            line = QLineF(col_edges[0], row_edges[index], col_edges[-1], row_edges[index])
            cell = (index, _band_index(col_edges, p0.x()))
            kind = "row"
        else:
            # Traço no eixo y: divide a célula na vertical -> nova coluna.
            x = (p0.x() + p1.x()) / 2
            band = _band_index(col_edges, x)
            index = band if x < (col_edges[band] + col_edges[band + 1]) / 2 else band + 1
            line = QLineF(col_edges[index], row_edges[0], col_edges[index], row_edges[-1])
            cell = (_band_index(row_edges, p0.y()), index)
            kind = "column"
        return {
            "kind": kind,
            "table": table,
            "index": index,
            "cell": cell,
            "line": line.translated(-offset),
        }

    def _draw_click(self, point, hit):
        self.setTextCursor(self.cursorForPosition(point))
        if hit is None:
            # Clique fora de qualquer tabela: encerra o modo Desenhar tabela.
            self.set_draw_mode(False)

    def _draw_stroke(self, start, end, hit):
        plan = self._stroke_plan(start, end, hit)
        if plan["kind"] == "cell":
            self._create_cell(plan["rect"])
            return
        table = plan["table"]
        if plan["kind"] == "row":
            self._insert_row(table, plan["index"])
        else:
            self._insert_column(table, plan["index"])
        self._place_cursor(table, *plan["cell"])

    def _create_cell(self, rect):
        """Cria uma célula do zero (tabela 1x1) onde o retângulo foi desenhado."""
        cursor = self.cursorForPosition(rect.topLeft().toPoint())
        current = cursor.currentTable()
        if current is not None:
            cursor.setPosition(outermost_table(current).lastPosition() + 1)
        elif cursor.block().length() > 1:
            # Parágrafo com texto: a nova tabela entra logo depois dele.
            cursor.movePosition(QTextCursor.MoveOperation.EndOfBlock)
        cursor.beginEditBlock()
        table = cursor.insertTable(1, 1)
        style_table(table)
        cursor.endEditBlock()
        self._place_cursor(table, 0, 0)

    def paintEvent(self, event):
        # Fundo dos blocos de código por baixo do texto; a etiqueta com a
        # linguagem por cima. Nada disso faz parte do documento.
        rects = self._visible_code_rects()
        if rects:
            palette = self.palette()
            fill, border = code_background_colors(
                palette.color(QPalette.ColorRole.Base), palette.color(QPalette.ColorRole.Text)
            )
            painter = QPainter(self.viewport())
            paint_code_backgrounds(painter, rects, fill, border)
            painter.end()
        super().paintEvent(event)
        if rects and not self._draw_mode:
            painter = QPainter(self.viewport())
            self._paint_code_chips(painter, rects)
            painter.end()
        else:
            self._code_chips = []
        start = self.cursorForPosition(QPoint(0, 0)).block()
        painter = QPainter(self.viewport())
        self._paint_footnote_rule(painter, start, self._scroll_offset().y() + self.viewport().height())
        painter.end()
        if self.focus_mode and not self._draw_mode:
            rect = self._focus_rect().translated(-self._scroll_offset())
            paint_focus_veil(self, rect.top() - 4, rect.bottom() + 4)
        if not self._draw_mode or self._stroke is None:
            return
        start, end = self._stroke
        if (end - start).manhattanLength() < QApplication.startDragDistance():
            return
        plan = self._stroke_plan(start, end, self._stroke_hit)
        accent = self.palette().color(QPalette.ColorRole.Highlight)
        painter = QPainter(self.viewport())
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        if plan["kind"] == "cell":
            fill = QColor(accent)
            fill.setAlpha(40)
            painter.setBrush(fill)
            painter.setPen(QPen(accent, 1.5, Qt.PenStyle.DashLine))
            painter.drawRect(plan["rect"])
        else:
            # Traço do lápis + onde a nova linha/coluna será criada.
            painter.setPen(QPen(accent, 1.2, Qt.PenStyle.DashLine))
            painter.drawLine(QLineF(QPointF(start), QPointF(end)))
            painter.setPen(
                QPen(accent, 3, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap)
            )
            painter.drawLine(plan["line"])
        painter.end()


class BrMarkWindow(QMainWindow):
    def __init__(self):
        super().__init__()

        # Caminho do arquivo atualmente aberto (para Salvar / Salvar Como)
        self.current_path = None

        # Evita disparar a sincronização quando estamos populando os widgets
        # programaticamente (ex.: ao abrir um arquivo).
        self._syncing = False

        # Indica alterações não salvas (documento "sujo").
        self._dirty = False

        # Último tamanho escolhido no diálogo Inserir tabela (linhas, colunas).
        self._table_size = (3, 3)

        self.setWindowTitle(APP_NAME)
        self.setWindowIcon(load_app_icon())
        self.resize(900, 650)

        self._build_tabs()
        self._build_toolbar()
        self._build_sidebar()
        self._build_menu()
        self._build_statusbar()

        self.setCentralWidget(self.tabs)
        self._retranslate_ui()

        # Estado inicial da barra de ferramentas (aba Visual ativa).
        self._update_toolbar_state(self.tabs.currentIndex())
        self._update_title()
        # Preferências de exibição salvas (modo foco; painel lateral aberto,
        # largura e lado).
        settings = app_settings()
        if settings.value("focusMode", False, type=bool):
            self.set_focus_mode(True)
        state = settings.value("windowState")
        if isinstance(state, QByteArray) and not state.isEmpty():
            self.restoreState(state)

    # ------------------------------------------------------------------ #
    # Construção da interface
    # ------------------------------------------------------------------ #
    def _build_tabs(self):
        self.tabs = QTabWidget()

        # Aba 1: Modo Visual (WYSIWYG), com suporte a tabelas.
        self.visual_edit = VisualTextEdit()
        self.visual_edit.save_handler = self.save_file_as
        self.visual_edit.setAcceptRichText(True)

        # Aba 2: Modo Código (Markdown) com fonte monoespaçada de sistema.
        self.markdown_edit = MarkdownTextEdit()
        mono = QFontDatabase.systemFont(QFontDatabase.SystemFont.FixedFont)
        if mono.family().lower() in ("", "monospace"):
            for family in ("Hack", "Fira Code", "DejaVu Sans Mono", "Monospace"):
                candidate = QFont(family)
                if candidate.exactMatch():
                    mono = candidate
                    break
        mono.setStyleHint(QFont.StyleHint.Monospace)
        mono.setPointSize(11)
        self.markdown_edit.setFont(mono)
        self.markdown_edit.setTabStopDistance(
            4 * self.markdown_edit.fontMetrics().horizontalAdvance(" ")
        )
        # Realce de sintaxe (só exibição). Colorir não é editar: o Qt avisa
        # "texto alterado" ao (re)colorir, então isso acontece sob a mesma
        # proteção das mudanças feitas pelo próprio programa.
        self._syncing = True
        try:
            self.markdown_highlighter = MarkdownHighlighter(self.markdown_edit.document())
        finally:
            self._syncing = False

        self.tabs.addTab(self.visual_edit, "")
        self.tabs.addTab(self.markdown_edit, "")

        # O motor é acionado pela mudança de aba.
        self.tabs.currentChanged.connect(self._on_tab_changed)

        # Marca o documento como modificado quando o usuário edita qualquer aba
        # (edições programáticas durante a sincronização são ignoradas).
        self.visual_edit.textChanged.connect(self._on_text_changed)
        self.visual_edit.extrasChanged.connect(self._on_text_changed)
        self.markdown_edit.textChanged.connect(self._on_text_changed)

    def _build_toolbar(self):
        # Barra de formatação no estilo LibreOffice: apenas ícones, com o nome
        # da função (e o atalho, se houver) exibido como dica ao pairar. Os
        # textos vêm de _retranslate_ui (idioma atual).
        self.toolbar = QToolBar()
        self.toolbar.setObjectName("formatToolbar")
        self.toolbar.setMovable(False)
        self.toolbar.setIconSize(QSize(TOOLBAR_ICON_SIZE, TOOLBAR_ICON_SIZE))
        self.toolbar.setToolButtonStyle(Qt.ToolButtonStyle.ToolButtonIconOnly)
        self.addToolBar(self.toolbar)

        self.format_actions = []

        def add(icon, slot, shortcut=None):
            action = QAction(duotone_icon(icon), "", self)
            if shortcut:
                action.setShortcut(QKeySequence(shortcut))
            # Botões "acesos" indicam a formatação sob o cursor.
            action.setCheckable(True)
            action.triggered.connect(slot)
            action.triggered.connect(self._sync_format_state)
            self.toolbar.addAction(action)
            self.format_actions.append(action)
            return action

        self.act_bold = add("bold", self._on_bold, "Ctrl+B")
        self.act_italic = add("italic", self._on_italic, "Ctrl+I")
        self.act_strike = add("strike", self._on_strikethrough)
        self.act_highlight = add("highlight", self._on_highlight, "Ctrl+Shift+H")
        self.act_link = add("link", self._on_link, "Ctrl+K")
        self.act_image = QAction(duotone_icon("image"), "", self)
        self.act_image.triggered.connect(lambda: self.visual_edit.insert_image_from_file())
        self.toolbar.addAction(self.act_image)
        self.toolbar.addSeparator()
        self.act_headings = {
            1: add("h1", lambda: self._apply_heading(1)),
            2: add("h2", lambda: self._apply_heading(2)),
            3: add("h3", lambda: self._apply_heading(3)),
        }
        self.toolbar.addSeparator()
        self.act_bullet = add("list-bullet", self._on_bullet_list)
        self.act_numbered = add("list-numbered", self._on_numbered_list)
        self.act_task = add("list-task", self._on_task_list)
        self.toolbar.addSeparator()
        self.act_quote = add("quote", self._on_blockquote)
        self.act_code = add("code", self._on_code_block)

        # Formatações de bloco não cabem numa célula de tabela do Markdown:
        # ficam desabilitadas enquanto o cursor estiver dentro de uma tabela.
        self.block_actions = [
            *self.act_headings.values(),
            self.act_bullet,
            self.act_numbered,
            self.act_task,
            self.act_quote,
            self.act_code,
        ]

        # Tabelas (também no menu Tabela).
        self.toolbar.addSeparator()
        self.act_insert_table = QAction(duotone_icon("table-insert"), "", self)
        self.act_insert_table.triggered.connect(self._on_insert_table)
        self.toolbar.addAction(self.act_insert_table)

        self.act_draw_table = QAction(duotone_icon("table-draw"), "", self)
        self.act_draw_table.setCheckable(True)
        self.act_draw_table.toggled.connect(self._on_draw_table_toggled)
        self.toolbar.addAction(self.act_draw_table)
        self.visual_edit.drawModeChanged.connect(self._on_draw_mode_changed)
        self.visual_edit.notice.connect(
            lambda message: self.statusBar().showMessage(message, 4000)
        )

        # Mantém os botões sincronizados com a posição/formatação do cursor.
        self.visual_edit.cursorPositionChanged.connect(self._sync_format_state)
        self.visual_edit.currentCharFormatChanged.connect(self._sync_format_state)
        self._sync_format_state()

    def _build_menu(self):
        menubar = self.menuBar()

        # Menu Arquivo
        self.file_menu = menubar.addMenu("")
        self.open_action = QAction(QIcon.fromTheme("document-open"), "", self)
        self.open_action.setShortcut(QKeySequence.StandardKey.Open)
        self.open_action.triggered.connect(self.open_file)
        self.file_menu.addAction(self.open_action)

        self.save_action = QAction(QIcon.fromTheme("document-save"), "", self)
        self.save_action.setShortcut(QKeySequence.StandardKey.Save)
        self.save_action.triggered.connect(self.save_file)
        self.file_menu.addAction(self.save_action)

        self.save_as_action = QAction(QIcon.fromTheme("document-save-as"), "", self)
        self.save_as_action.setShortcut(QKeySequence.StandardKey.SaveAs)
        self.save_as_action.triggered.connect(self.save_file_as)
        self.file_menu.addAction(self.save_as_action)

        # Exportar: o conteúdo da aba Visual em outros formatos (o arquivo
        # Markdown não muda).
        self.export_menu = self.file_menu.addMenu(QIcon.fromTheme("document-export"), "")
        self.export_pdf_action = QAction(QIcon.fromTheme("application-pdf"), "", self)
        self.export_pdf_action.triggered.connect(lambda: self.export_file("pdf"))
        self.export_menu.addAction(self.export_pdf_action)
        self.export_html_action = QAction(QIcon.fromTheme("text-html"), "", self)
        self.export_html_action.triggered.connect(lambda: self.export_file("html"))
        self.export_menu.addAction(self.export_html_action)

        # Idiomas: os que têm tradução em locales/, cada um no próprio idioma.
        self.language_menu = self.file_menu.addMenu(
            QIcon.fromTheme("preferences-desktop-locale"), ""
        )
        self.language_group = QActionGroup(self)
        self.language_group.setExclusive(True)
        self.no_language_action = None
        for code in available_languages():
            action = QAction(language_name(code), self)
            action.setCheckable(True)
            action.setChecked(code == current_language())
            action.setData(code)
            action.triggered.connect(lambda _checked=False, c=code: self.set_language(c))
            self.language_group.addAction(action)
            self.language_menu.addAction(action)
        if not self.language_group.actions():
            self.no_language_action = self.language_menu.addAction("")
            self.no_language_action.setEnabled(False)

        self.file_menu.addSeparator()

        self.quit_action = QAction(QIcon.fromTheme("application-exit"), "", self)
        self.quit_action.setShortcut(QKeySequence.StandardKey.Quit)
        self.quit_action.triggered.connect(self.close)
        self.file_menu.addAction(self.quit_action)

        # Menu Inserir (aba Visual)
        self.insert_menu = menubar.addMenu("")
        self.insert_menu.addAction(self.act_link)
        self.insert_menu.addAction(self.act_image)
        self.insert_menu.addSeparator()
        self.act_footnote = QAction(QIcon.fromTheme("format-text-superscript"), "", self)
        self.act_footnote.setShortcut(QKeySequence("Ctrl+Alt+F"))
        self.act_footnote.triggered.connect(lambda: (self.visual_edit.insert_footnote(), self.visual_edit.setFocus()))
        self.insert_menu.addAction(self.act_footnote)
        self.act_formula = QAction(QIcon.fromTheme("draw-text", QIcon.fromTheme("insert-math-expression")), "", self)
        self.act_formula.setShortcut(QKeySequence("Ctrl+M"))
        self.act_formula.triggered.connect(lambda: (self.visual_edit.insert_formula(), self.visual_edit.setFocus()))
        self.insert_menu.addAction(self.act_formula)
        self.insert_menu.addSeparator()
        self.act_abbreviations = QAction(QIcon.fromTheme("format-text-underline"), "", self)
        self.act_abbreviations.triggered.connect(self.visual_edit.edit_abbreviations)
        self.insert_menu.addAction(self.act_abbreviations)

        # Menu Tabela
        self.table_menu = menubar.addMenu("")
        self.table_menu.addAction(self.act_insert_table)
        self.table_menu.addAction(self.act_draw_table)
        self.table_menu.addSeparator()
        self.align_actions = {}
        for kind in ("left", "center", "right"):
            action = QAction(QIcon.fromTheme(f"format-justify-{kind}"), "", self)
            action.triggered.connect(lambda _checked=False, k=kind: self._on_align_column(k))
            self.table_menu.addAction(action)
            self.align_actions[kind] = action

        # Menu Exibir
        self.view_menu = menubar.addMenu("")
        self.sidebar_action = self.sidebar.toggleViewAction()
        self.sidebar_action.setIcon(QIcon.fromTheme("sidebar-show", QIcon.fromTheme("view-split-left-right")))
        self.sidebar_action.setShortcut(QKeySequence("Ctrl+Shift+L"))
        self.view_menu.addAction(self.sidebar_action)
        self.focus_action = QAction(QIcon.fromTheme("view-fullscreen"), "", self)
        self.focus_action.setCheckable(True)
        self.focus_action.setShortcut(QKeySequence("F8"))
        self.focus_action.toggled.connect(self.set_focus_mode)
        self.view_menu.addAction(self.focus_action)

        # Menu Sobre
        self.about_menu = menubar.addMenu("")
        self.about_action = QAction(QIcon.fromTheme("help-about"), "", self)
        self.about_action.triggered.connect(self.show_about)
        self.about_menu.addAction(self.about_action)

    def _build_sidebar(self):
        """Painel lateral (Exibir → Barra lateral): arquivos da pasta, busca
        nos documentos e sumário do documento aberto."""
        self.sidebar = QDockWidget(self)
        self.sidebar.setObjectName("sidebar")
        self.sidebar.setFeatures(QDockWidget.DockWidgetFeature.DockWidgetClosable)
        self.sidebar.setAllowedAreas(Qt.DockWidgetArea.LeftDockWidgetArea | Qt.DockWidgetArea.RightDockWidgetArea)
        self.sidebar_tabs = QTabWidget()
        self.sidebar_tabs.setDocumentMode(True)
        self.sidebar.setWidget(self.sidebar_tabs)
        self.addDockWidget(Qt.DockWidgetArea.LeftDockWidgetArea, self.sidebar)
        self.sidebar.hide()  # na primeira vez, fechado (como no Typora)

        # Arquivos: a pasta do documento, só com documentos.
        files = QWidget()
        self.folder_up_button = QToolButton()
        self.folder_up_button.setIcon(QIcon.fromTheme("go-up"))
        self.folder_up_button.setAutoRaise(True)
        self.folder_up_button.clicked.connect(
            lambda: self.set_sidebar_folder(os.path.dirname(self.sidebar_folder))
        )
        self.folder_choose_button = QToolButton()
        self.folder_choose_button.setIcon(QIcon.fromTheme("folder-open"))
        self.folder_choose_button.setAutoRaise(True)
        self.folder_choose_button.clicked.connect(self._choose_sidebar_folder)
        self.folder_label = QLabel()
        bar = QHBoxLayout()
        bar.setContentsMargins(4, 2, 4, 2)
        bar.addWidget(self.folder_label, 1)
        bar.addWidget(self.folder_up_button)
        bar.addWidget(self.folder_choose_button)
        self.file_model = QFileSystemModel(self)
        self.file_model.setNameFilters(DOCUMENT_PATTERNS)
        self.file_model.setNameFilterDisables(False)  # esconde os outros arquivos
        self.file_model.setFilter(QDir.Filter.AllDirs | QDir.Filter.Files | QDir.Filter.NoDotAndDotDot)
        self.file_tree = QTreeView()
        self.file_tree.setModel(self.file_model)
        for column in range(1, self.file_model.columnCount()):
            self.file_tree.hideColumn(column)
        self.file_tree.setHeaderHidden(True)
        self.file_tree.activated.connect(self._on_file_activated)
        layout = QVBoxLayout(files)
        layout.setContentsMargins(0, 0, 0, 0)
        layout.setSpacing(0)
        layout.addLayout(bar)
        layout.addWidget(self.file_tree)
        self.sidebar_tabs.addTab(files, "")

        # Sumário: os títulos do documento (refeito logo depois de uma pausa).
        self.outline_tree = QTreeWidget()
        self.outline_tree.setHeaderHidden(True)
        self.outline_tree.itemActivated.connect(self._on_outline_activated)
        self.outline_tree.itemClicked.connect(self._on_outline_activated)
        self.sidebar_tabs.addTab(self.outline_tree, "")
        self._outline_timer = QTimer(self)
        self._outline_timer.setSingleShot(True)
        self._outline_timer.setInterval(400)
        self._outline_timer.timeout.connect(self._update_outline)
        for signal in (self.visual_edit.textChanged, self.markdown_edit.textChanged, self.tabs.currentChanged):
            signal.connect(self._outline_timer.start)
        self.sidebar_tabs.currentChanged.connect(self._outline_timer.start)

        # Busca nos documentos da pasta.
        search = QWidget()
        self.search_edit = QLineEdit()
        self.search_edit.setClearButtonEnabled(True)
        self.search_status = QLabel()
        self.search_status.setForegroundRole(QPalette.ColorRole.PlaceholderText)
        self.search_results = QTreeWidget()
        self.search_results.setHeaderHidden(True)
        self.search_results.itemActivated.connect(self._on_search_result)
        self.search_results.itemClicked.connect(self._on_search_result)
        layout = QVBoxLayout(search)
        layout.setContentsMargins(4, 4, 4, 0)
        layout.addWidget(self.search_edit)
        layout.addWidget(self.search_status)
        layout.addWidget(self.search_results)
        self.sidebar_tabs.addTab(search, "")
        self._search_timer = QTimer(self)
        self._search_timer.setSingleShot(True)
        self._search_timer.setInterval(350)
        self._search_timer.timeout.connect(self._start_search)
        self.search_edit.textChanged.connect(self._search_timer.start)
        self.search_edit.returnPressed.connect(self._start_search)
        self._searches = []
        self._search_generation = 0
        self._search_counts = (0, 0)

        folder = app_settings().value("sidebarFolder", "", type=str)
        self.set_sidebar_folder(folder if os.path.isdir(folder) else os.path.expanduser("~"))

    def set_sidebar_folder(self, folder):
        folder = os.path.abspath(folder or os.path.expanduser("~"))
        self.sidebar_folder = folder
        self.file_model.setRootPath(folder)
        self.file_tree.setRootIndex(self.file_model.index(folder))
        self.folder_label.setText(os.path.basename(folder) or folder)
        self.folder_label.setToolTip(folder)
        self.folder_up_button.setEnabled(os.path.dirname(folder) != folder)
        app_settings().setValue("sidebarFolder", folder)
        if self.current_path:
            self.file_tree.setCurrentIndex(self.file_model.index(self.current_path))

    def _choose_sidebar_folder(self):
        folder = QFileDialog.getExistingDirectory(self, self.tr("Choose Folder"), self.sidebar_folder)
        if folder:
            self.set_sidebar_folder(folder)

    def _follow_document_folder(self, path):
        """A árvore de arquivos acompanha o documento aberto."""
        folder = os.path.dirname(os.path.abspath(path))
        if not _is_inside(folder, self.sidebar_folder):
            self.set_sidebar_folder(folder)
        self.file_tree.setCurrentIndex(self.file_model.index(os.path.abspath(path)))

    def open_document(self, path):
        """Abre outro documento pelo painel (pergunta antes de descartar)."""
        if self.current_path and os.path.abspath(path) == os.path.abspath(self.current_path):
            return True
        if not self.maybe_save(self.tr("Do you want to save before opening another document?")):
            return False
        return self.load_path(path)

    def _on_file_activated(self, index):
        path = self.file_model.filePath(index)
        if os.path.isfile(path):
            self.open_document(path)

    def _update_outline(self):
        if not self.sidebar.isVisible() or self.sidebar_tabs.currentWidget() is not self.outline_tree:
            return
        visual = self.tabs.currentIndex() == TAB_VISUAL
        entries = (
            outline_from_document(self.visual_edit.document())
            if visual
            else outline_from_markdown(self.markdown_edit.toPlainText())
        )
        self.outline_tree.clear()
        stack = []  # (nível, item)
        for level, title, number in entries:
            while stack and stack[-1][0] >= level:
                stack.pop()
            item = QTreeWidgetItem([title])
            item.setData(0, Qt.ItemDataRole.UserRole, number)
            item.setToolTip(0, title)
            (stack[-1][1].addChild(item) if stack else self.outline_tree.addTopLevelItem(item))
            stack.append((level, item))
        self.outline_tree.expandAll()
        if not entries:
            empty = QTreeWidgetItem([self.tr("No headings in this document")])
            empty.setFlags(Qt.ItemFlag.NoItemFlags)
            self.outline_tree.addTopLevelItem(empty)

    def _on_outline_activated(self, item, _column=0):
        number = item.data(0, Qt.ItemDataRole.UserRole)
        if number is None:
            return
        if self.tabs.currentIndex() == TAB_VISUAL:
            editor = self.visual_edit
            block = editor.document().findBlockByNumber(number)
            editor.setTextCursor(QTextCursor(block))
            top = editor.document().documentLayout().blockBoundingRect(block).top()
            editor.verticalScrollBar().setValue(int(top))
        else:
            editor = self.markdown_edit
            block = editor.document().findBlockByNumber(number)
            editor.setTextCursor(QTextCursor(block))
            editor.verticalScrollBar().setValue(number)
        editor.setFocus()

    def _start_search(self):
        self._search_timer.stop()
        query = self.search_edit.text().strip()
        for search in self._searches:
            search.cancelled = True
        self._search_generation += 1
        self.search_results.clear()
        self._search_counts = (0, 0)
        if len(query) < 2:
            self.search_status.setText("")
            return
        texts = {}
        if self.current_path:
            # O documento aberto entra com o texto atual (mesmo não salvo).
            texts[os.path.abspath(self.current_path)] = self._current_markdown()
        search = DocumentSearch(self._search_generation, self.sidebar_folder, query, texts, self)
        search.found.connect(self._on_search_found)
        search.finished.connect(lambda s=search: self._on_search_finished(s))
        self._searches.append(search)
        self.search_status.setText(self.tr("Searching…"))
        search.start()

    def _on_search_found(self, generation, path, matches):
        if generation != self._search_generation:
            return
        query = self.search_edit.text().strip()
        relative = os.path.relpath(path, self.sidebar_folder)
        file_item = QTreeWidgetItem([relative])
        file_item.setToolTip(0, path)
        file_item.setIcon(0, QIcon.fromTheme("text-markdown", QIcon.fromTheme("text-x-generic")))
        file_item.setData(0, Qt.ItemDataRole.UserRole, (path, 1, 0, query))
        for number, text, occurrence in matches:
            child = QTreeWidgetItem([f"{number}: {text}"])
            child.setToolTip(0, text)
            child.setData(0, Qt.ItemDataRole.UserRole, (path, number, occurrence, query))
            file_item.addChild(child)
        self.search_results.addTopLevelItem(file_item)
        file_item.setExpanded(True)
        files, total = self._search_counts
        self._search_counts = (files + 1, total + len(matches))
        self._show_search_counts()

    def _on_search_finished(self, search):
        if search in self._searches:
            self._searches.remove(search)
        if search.generation == self._search_generation and not search.cancelled:
            self._show_search_counts()

    def _show_search_counts(self):
        files, total = self._search_counts
        locale = QLocale(current_language())
        if total:
            self.search_status.setText(
                self.tr("Results: {count} · Files: {files}").format(
                    count=locale.toString(total), files=locale.toString(files)
                )
            )
        else:
            self.search_status.setText(self.tr("No results"))

    def _on_search_result(self, item, _column=0):
        data = item.data(0, Qt.ItemDataRole.UserRole)
        if not data:
            return
        path, line, occurrence, query = data
        if not self.open_document(path):
            return
        flags = QTextDocument.FindFlag(0)
        if self.tabs.currentIndex() == TAB_VISUAL:
            editor, found = self.visual_edit, QTextCursor()
            cursor = QTextCursor(editor.document())
            for _ in range(occurrence + 1):  # a mesma ocorrência do arquivo
                cursor = editor.document().find(query, cursor, flags)
                if cursor.isNull():
                    break
                found = cursor
            if found.isNull():
                found = editor.document().find(query, 0, flags)
        else:
            editor = self.markdown_edit
            block = editor.document().findBlockByNumber(line - 1)
            found = editor.document().find(query, block.position(), flags)
        if not found.isNull():
            editor.setTextCursor(found)
            editor.ensureCursorVisible()
        editor.setFocus()

    def _build_statusbar(self):
        # A barra de status mostra as dicas das ações e, no modo Desenhar
        # tabela, as instruções de uso.
        self.draw_hint = QLabel()
        self.statusBar().addWidget(self.draw_hint)
        self.draw_hint.hide()
        # Contador de palavras, caracteres e tempo de leitura (ou da seleção),
        # atualizado logo depois de uma pausa na digitação.
        self.counter_label = QLabel()
        self.statusBar().addPermanentWidget(self.counter_label)
        self._counter_timer = QTimer(self)
        self._counter_timer.setSingleShot(True)
        self._counter_timer.setInterval(250)
        self._counter_timer.timeout.connect(self._update_counter)
        for signal in (
            self.visual_edit.textChanged, self.visual_edit.selectionChanged,
            self.markdown_edit.textChanged, self.markdown_edit.selectionChanged,
            self.tabs.currentChanged,
        ):
            signal.connect(self._counter_timer.start)

    # ------------------------------------------------------------------ #
    # Idioma
    # ------------------------------------------------------------------ #
    def _retranslate_ui(self):
        """Todos os textos fixos da janela, no idioma atual.

        Roda ao abrir e de novo a cada troca de idioma (evento LanguageChange
        do Qt). Diálogos e mensagens são criados na hora e já saem traduzidos.
        """

        def label(action, text, status=None, shortcut_in_tip=True):
            action.setText(text)
            plain = plain_action_text(text)
            tip = plain
            shortcut = action.shortcut()
            if shortcut_in_tip and not shortcut.isEmpty():
                tip = f"{plain} ({shortcut.toString(QKeySequence.SequenceFormat.NativeText)})"
            action.setToolTip(tip)
            action.setStatusTip(status or plain)

        self.toolbar.setWindowTitle(self.tr("Formatting"))
        label(self.act_bold, self.tr("Bold"))
        label(self.act_italic, self.tr("Italic"))
        label(self.act_strike, self.tr("Strikethrough"))
        label(self.act_highlight, self.tr("Highlight"))
        label(self.act_link, self.tr("Insert Link"))
        label(
            self.act_image,
            self.tr("Insert &Image..."),
            self.tr('Inserts images (saved in the "{folder}" folder next to the document)').format(
                folder=images_dir_name()
            ),
        )
        for level, action in self.act_headings.items():
            label(action, self.tr("Heading {level}").format(level=level))
        label(self.act_bullet, self.tr("Bulleted List"))
        label(self.act_numbered, self.tr("Numbered List"))
        label(self.act_task, self.tr("Task List"))
        label(self.act_quote, self.tr("Quote"))
        label(self.act_code, self.tr("Code Block"))
        label(self.act_insert_table, self.tr("&Insert Table..."),
              self.tr("Inserts a table at the cursor position"))
        label(self.act_draw_table, self.tr("&Draw Table"),
              self.tr("Draws table cells, rows and columns with the mouse"))

        self.file_menu.setTitle(self.tr("&File"))
        self.open_action.setText(self.tr("&Open..."))
        self.save_action.setText(self.tr("&Save"))
        self.save_as_action.setText(self.tr("Save &As..."))
        self.export_menu.setTitle(self.tr("&Export"))
        label(self.export_pdf_action, self.tr("As &PDF..."),
              self.tr("Exports the Visual tab content as PDF (A4)"))
        label(self.export_html_action, self.tr("As &HTML..."),
              self.tr("Exports the Visual tab content as an HTML page"))
        self.language_menu.setTitle(self.tr("&Languages"))
        if self.no_language_action is not None:
            self.no_language_action.setText(self.tr("No translations found"))
        self.quit_action.setText(self.tr("&Quit"))
        self.table_menu.setTitle(self.tr("&Table"))
        self.insert_menu.setTitle(self.tr("&Insert"))
        label(self.act_footnote, self.tr("&Footnote"),
              self.tr("Inserts a footnote number here and the note at the end of the document"))
        label(self.act_formula, self.tr("F&ormula..."), self.tr("Inserts a LaTeX formula ($...$)"))
        label(self.act_abbreviations, self.tr("A&bbreviations..."),
              self.tr("Abbreviations of the document, explained when hovering the word"))
        self.view_menu.setTitle(self.tr("&View"))
        label(self.align_actions["left"], self.tr("Align Column &Left"))
        label(self.align_actions["center"], self.tr("&Center Column"))
        label(self.align_actions["right"], self.tr("Align Column &Right"))
        label(self.sidebar_action, self.tr("&Sidebar"),
              self.tr("Shows the files of the folder, search and the outline of the document"))
        self.sidebar.setWindowTitle(plain_action_text(self.tr("&Sidebar")))
        self.sidebar_tabs.setTabText(0, self.tr("Files"))
        self.sidebar_tabs.setTabText(1, self.tr("Outline"))
        self.sidebar_tabs.setTabText(2, self.tr("Search"))
        self.folder_up_button.setToolTip(self.tr("Parent Folder"))
        self.folder_choose_button.setToolTip(self.tr("Choose Folder..."))
        self.search_edit.setPlaceholderText(self.tr("Search the documents of this folder"))
        if self.search_edit.text().strip():
            self._show_search_counts()
        self._update_outline()
        label(self.focus_action, self.tr("&Focus Mode"),
              self.tr("Dims everything except the paragraph being edited"))
        self.about_menu.setTitle(self.tr("&About"))
        self.about_action.setText(self.tr("About {app}").format(app=APP_NAME))

        self.tabs.setTabText(TAB_VISUAL, self.tr("Visual"))
        self.tabs.setTabText(TAB_MARKDOWN, self.tr("Markdown"))
        self.draw_hint.setText(
            self.tr(
                "Draw table — drag: outside a table → cell · horizontally → row · "
                "vertically → column · click outside or Esc → exit"
            )
        )
        self.visual_edit.viewport().update()  # etiqueta "linguagem" dos blocos de código
        self._update_counter()
        self._update_title()

    def set_language(self, code):
        """Arquivo → Idiomas: troca na hora e guarda a escolha."""
        settings = app_settings()
        settings.setValue("language", code)
        settings.sync()
        apply_language(code)  # o Qt envia LanguageChange -> _retranslate_ui
        for action in self.language_group.actions():
            action.setChecked(action.data() == code)

    # ------------------------------------------------------------------ #
    # Tabelas
    # ------------------------------------------------------------------ #
    def _on_insert_table(self):
        dialog = InsertTableDialog(self, *self._table_size)
        if dialog.exec() != QDialog.DialogCode.Accepted:
            return
        self._table_size = dialog.values()
        rows, columns = self._table_size
        if self.tabs.currentIndex() == TAB_MARKDOWN:
            self._insert_markdown_table(rows, columns)
        else:
            self.visual_edit.insert_table(rows, columns)

    def _insert_markdown_table(self, rows, columns):
        """Na aba Markdown, insere o esqueleto da tabela em linhas próprias."""
        editor = self.markdown_edit
        cursor = editor.textCursor()
        cursor.clearSelection()
        block = cursor.block()
        # A tabela precisa de uma linha em branco antes e depois dela.
        if cursor.positionInBlock() > 0:
            prefix = "\n\n"
        elif block.previous().isValid() and block.previous().text().strip():
            prefix = "\n"
        else:
            prefix = ""
        if not cursor.atBlockEnd():
            suffix = "\n\n"
        elif not block.next().isValid() or block.next().text().strip():
            suffix = "\n"
        else:
            suffix = ""
        start = cursor.position()
        cursor.insertText(prefix + markdown_table_skeleton(rows, columns) + suffix)
        # Cursor na primeira célula do cabeçalho, pronto para digitar.
        cursor.setPosition(start + len(prefix) + 2)
        editor.setTextCursor(cursor)
        editor.setFocus()

    def _on_draw_table_toggled(self, checked):
        self.visual_edit.set_draw_mode(checked)
        if checked:
            self.visual_edit.setFocus()

    def _on_draw_mode_changed(self, enabled):
        if self.act_draw_table.isChecked() != enabled:
            self.act_draw_table.setChecked(enabled)
        self.draw_hint.setVisible(enabled)

    # ------------------------------------------------------------------ #
    # Sincronização (Core Logic)
    # ------------------------------------------------------------------ #
    def _on_tab_changed(self, index):
        if index != TAB_VISUAL:
            self.visual_edit.set_draw_mode(False)

        if self._syncing:
            return

        self._syncing = True
        try:
            if index == TAB_MARKDOWN:
                # Fluxo A: Visual -> Markdown
                html = self.visual_edit.annotated_html()
                md_text = self._html_to_markdown(html)
                self.markdown_edit.setPlainText(md_text)
            elif index == TAB_VISUAL:
                # Fluxo B: Markdown -> Visual
                raw = self.markdown_edit.toPlainText()
                html = self._markdown_to_html(raw)
                self.visual_edit.set_html_document(html)
        finally:
            self._syncing = False

        self._update_toolbar_state(index)

    def _html_to_markdown(self, html):
        """Converte o HTML do QTextEdit em Markdown, limpando metadados do Qt."""
        body = self._extract_body(html)
        # Notas de rodapé e abreviações vão no fim do Markdown.
        body, notes, references, abbreviations = split_document_extras(body)
        body = self._qt_styles_to_semantic(body)
        # Tabelas são convertidas à parte (o markdownify não preserva quebras
        # de linha nas células nem o alinhamento das colunas).
        body, tables = extract_tables(body, {token: f"[^{label}]" for token, label in references.items()})
        markdown_text = BrMarkConverter().convert(body)
        for token, table_md in tables.items():
            markdown_text = markdown_text.replace(token, "\n\n" + table_md + "\n\n")
        markdown_text += self._footnotes_markdown(notes) + abbreviations_markdown(abbreviations)
        for token, label in references.items():
            markdown_text = markdown_text.replace(token, f"[^{label}]")
        return self._sanitize_markdown(markdown_text)

    def _footnotes_markdown(self, notes):
        """[^rótulo]: texto — uma linha por nota (parágrafos extras recuados)."""
        if not notes:
            return ""
        parts = []
        for label, paragraphs in notes.items():
            texts = [
                BrMarkConverter().convert(self._qt_styles_to_semantic(paragraph)).strip()
                for paragraph in paragraphs
            ]
            texts = [text for text in texts if text] or [""]
            extra = "".join("\n\n    " + text.replace("\n", "\n    ") for text in texts[1:])
            parts.append((f"[^{label}]: {texts[0]}{extra}", bool(extra)))
        out = parts[0][0]
        for (text, _), (_, previous_long) in zip(parts[1:], parts):
            out += ("\n\n" if previous_long else "\n") + text
        return "\n\n" + out + "\n"

    def _markdown_to_html(self, raw):
        md = new_markdown()
        html_out = md.convert(raw)
        abbreviations = markdown_abbreviations(md, raw)
        # Cabeçalhos de tabela: <th> -> <td>. O destaque do cabeçalho é
        # aplicado pelo editor; o <th> faria o Qt centralizar o texto, o que
        # seria salvo como alinhamento ":---:" que não existe no arquivo.
        html_out = re.sub(r"(?i)<(/?)th(\s[^>]*)?>", r"<\1td\2>", html_out)
        # <del> literal vindo do arquivo: o QTextEdit (Qt < 6.11) não o
        # renderiza; reescreve como <s>, que é suportado.
        html_out = re.sub(r"(?i)<(/?)del(\s[^>]*)?>", r"<\1s\2>", html_out)
        # Itens de tarefa: o `markdown` gera "<li>[ ] ...". Reescreve com as
        # classes que o QTextEdit usa para exibir as caixas de seleção.
        html_out = _TASK_UNCHECKED_RE.sub(r'<li class="unchecked">\1', html_out)
        html_out = _TASK_CHECKED_RE.sub(r'<li class="checked">\1', html_out)
        # Notas, definições e blocos de código: o que é cada parágrafo e onde
        # cada bloco começa (apply_block_marks, apply_code_marks).
        html_out = mark_code_blocks(mark_extended_blocks(html_out))
        return html_out + abbreviations_comment(abbreviations)

    @staticmethod
    def _extract_body(html):
        """Remove a tag <head> e isola o conteúdo de <body> gerado pelo Qt."""
        # Remove o bloco <head>...</head> (contém os metadados CSS do Qt).
        html = re.sub(r"(?is)<head.*?</head>", "", html)
        # Isola o conteúdo de <body>...</body>, se existir.
        match = re.search(r"(?is)<body[^>]*>(.*)</body>", html)
        if match:
            html = match.group(1)
        return html

    @staticmethod
    def _qt_styles_to_semantic(body):
        """Normaliza os estilos/estruturas do Qt em HTML semântico.

        O QTextEdit exporta a formatação como CSS inline e estruturas próprias
        que o markdownify não reconhece. Aqui convertemos para o equivalente
        semântico antes de gerar o Markdown:

        * negrito/itálico/tachado (``font-weight``/``font-style``/
          ``text-decoration``) -> ``<strong>``/``<em>``/``<del>``;
        * citação (parágrafo com ``margin-left``) -> ``<blockquote>``;
        * bloco de código (vários ``<pre>``, um por linha) -> um único ``<pre>``;
        * itens de tarefa (``<li class="unchecked/checked">``) -> prefixo
          ``[ ]``/``[x]`` reconhecido como task list pelo markdownify.

        Estilos sem equivalente em Markdown (ex.: ``color:``) são descartados.
        """
        soup = BeautifulSoup(body, "html.parser")

        # Dentro de cabeçalhos, a formatação inline é redundante: remove os
        # spans para não gerar Markdown como "# **Titulo**". Um "#" no fim do
        # título ("C#") seria lido como fechamento opcional do título.
        for heading in soup.find_all(re.compile(r"^h[1-6]$")):
            for span in heading.find_all("span"):
                if _HIGHLIGHT_STYLE_RE.search(span.get("style", "") or ""):
                    span.name, span.attrs = "mark", {}  # o marca-texto não é implícito
                else:
                    span.unwrap()
            strings = [t for t in heading.find_all(string=True) if t.strip()]
            if strings and strings[-1].rstrip().endswith("#"):
                strings[-1].replace_with(
                    re.sub(r"(#+)(\s*)$", lambda m: "\\#" * len(m.group(1)) + m.group(2), str(strings[-1]))
                )

        # Spans com estilo inline -> tags semânticas aninhadas. Os demais
        # (inclusive o span monoespaçado dentro de <pre>) são desembrulhados.
        for span in soup.find_all("span"):
            style = span.get("style", "") or ""
            weight = re.search(r"font-weight:\s*(\w+)", style)
            is_bold = bool(weight) and (
                weight.group(1) == "bold"
                or (weight.group(1).isdigit() and int(weight.group(1)) >= 600)
            )
            is_italic = bool(re.search(r"font-style:\s*italic", style))
            is_strike = bool(re.search(r"text-decoration:[^;]*line-through", style))
            is_mark = bool(_HIGHLIGHT_STYLE_RE.search(style))
            family = re.search(r"font-family:([^;]*)", style)
            is_code = (
                bool(family)
                and "mono" in family.group(1).lower()
                and span.find_parent("pre") is None
            )

            tags = []
            if is_code:
                tags.append("code")  # código inline (`assim`), o mais interno
            if is_bold:
                tags.append("strong")
            if is_italic:
                tags.append("em")
            if is_strike:
                tags.append("del")
            if is_mark:
                tags.append("mark")

            if not tags:
                span.unwrap()
                continue

            span.name = tags[0]
            span.attrs = {}
            node = span
            for tag in tags[1:]:
                node = node.wrap(soup.new_tag(tag))

        # O Qt exporta um <span> por trecho de formato igual: "==**a** b=="
        # vira dois marca-textos vizinhos; eles voltam a ser um só.
        for mark in soup.find_all("mark"):
            if mark.parent is None:
                continue
            following = mark.next_sibling
            while following is not None and getattr(following, "name", None) == "mark":
                after = following.next_sibling
                for child in list(following.contents):
                    mark.append(child.extract())
                following.decompose()
                following = after

        # Parágrafos recuados pelo Qt (margin-left) -> citação (<blockquote>).
        for p in soup.find_all("p"):
            margin = re.search(r"margin-left:\s*(\d+)", p.get("style", "") or "")
            if margin and int(margin.group(1)) >= QUOTE_MARGIN:
                p.attrs.pop("style", None)
                p.wrap(soup.new_tag("blockquote"))

        # O Qt exporta blocos de código como vários <pre> (um por linha);
        # mescla os <pre> consecutivos de um mesmo bloco (annotate_code_html)
        # num único bloco para o markdownify.
        for pre in soup.find_all("pre"):
            if pre.parent is None:  # já incorporado a um <pre> anterior
                continue
            pre.attrs.pop("style", None)
            code = pre.get("data-brmark-code")
            sibling = pre.find_next_sibling()
            while sibling is not None and sibling.name == "pre" and sibling.get("data-brmark-code") == code:
                pre.append("\n")
                for child in list(sibling.contents):
                    pre.append(child.extract())
                following = sibling.find_next_sibling()
                sibling.decompose()
                sibling = following

        # Links: endereço sem espaços nem ")" solto, que quebrariam o
        # [texto](endereço) no Markdown.
        for anchor in soup.find_all("a", href=True):
            anchor["href"] = _markdown_safe_url(anchor["href"])
        for image in soup.find_all("img", src=True):
            image["src"] = _markdown_safe_url(image["src"])

        # Marcas literais no início de linha continuam texto ao reabrir.
        _escape_line_starts(soup)

        # Itens de tarefa do Qt -> sintaxe de task list do Markdown.
        for li in soup.find_all("li"):
            classes = li.get("class") or []
            if "checked" in classes:
                li.insert(0, "[x] ")
                del li["class"]
            elif "unchecked" in classes:
                li.insert(0, "[ ] ")
                del li["class"]

        return str(soup)

    @staticmethod
    def _sanitize_markdown(text):
        """Sanitiza quebras de linha múltiplas para evitar espaçamento excessivo."""
        # Normaliza finais de linha.
        text = text.replace("\r\n", "\n").replace("\r", "\n")
        # Remove espaços em branco no fim de cada linha.
        text = re.sub(r"[ \t]+\n", "\n", text)
        # Colapsa 3+ quebras de linha em no máximo uma linha em branco.
        text = re.sub(r"\n{3,}", "\n\n", text)
        return text.strip() + "\n"

    # ------------------------------------------------------------------ #
    # Ações da barra de ferramentas (manipulam o QTextCursor do QTextEdit)
    # ------------------------------------------------------------------ #
    def _on_bold(self):
        cursor = self.visual_edit.textCursor()
        fmt = QTextCharFormat()
        current = cursor.charFormat().fontWeight()
        weight = QFont.Weight.Normal if current > QFont.Weight.Normal else QFont.Weight.Bold
        fmt.setFontWeight(weight)
        self._merge_char_format(cursor, fmt)

    def _on_italic(self):
        cursor = self.visual_edit.textCursor()
        fmt = QTextCharFormat()
        fmt.setFontItalic(not cursor.charFormat().fontItalic())
        self._merge_char_format(cursor, fmt)

    def _on_link(self):
        self.visual_edit.edit_link()

    def _on_strikethrough(self):
        cursor = self.visual_edit.textCursor()
        fmt = QTextCharFormat()
        fmt.setFontStrikeOut(not cursor.charFormat().fontStrikeOut())
        self._merge_char_format(cursor, fmt)

    def _on_highlight(self):
        cursor = self.visual_edit.textCursor()
        self.visual_edit.set_highlight(cursor, not is_highlight(cursor.charFormat()))
        self.visual_edit.setFocus()

    def _merge_char_format(self, cursor, fmt):
        if not cursor.hasSelection():
            cursor.select(QTextCursor.SelectionType.WordUnderCursor)
        cursor.mergeCharFormat(fmt)
        self.visual_edit.mergeCurrentCharFormat(fmt)
        self.visual_edit.setFocus()

    def _apply_heading(self, level):
        self.visual_edit.apply_heading(level)
        self.visual_edit.setFocus()

    def _on_bullet_list(self):
        self.visual_edit.make_list(numbered=False)
        self.visual_edit.setFocus()

    def _on_numbered_list(self):
        self.visual_edit.make_list(numbered=True)
        self.visual_edit.setFocus()

    def _on_task_list(self):
        self.visual_edit.make_task()
        self.visual_edit.setFocus()

    def _on_blockquote(self):
        self.visual_edit.toggle_quote()
        self.visual_edit.setFocus()

    def _on_align_column(self, alignment):
        cursor = self.visual_edit.textCursor()
        table = cursor.currentTable()
        if table is not None:
            self.visual_edit.align_column(table, table.cellAt(cursor).column(), alignment)
            self.visual_edit.setFocus()

    def set_focus_mode(self, enabled):
        """Exibir → Modo foco (nas duas abas); a escolha fica salva."""
        self.visual_edit.set_focus_mode(enabled)
        self.markdown_edit.set_focus_mode(enabled)
        if self.focus_action.isChecked() != bool(enabled):
            self.focus_action.setChecked(bool(enabled))
        settings = app_settings()
        settings.setValue("focusMode", bool(enabled))

    def _update_counter(self):
        """Barra de status: palavras, caracteres e tempo de leitura da aba
        atual; com texto selecionado, os da seleção."""
        editor = self.visual_edit if self.tabs.currentIndex() == TAB_VISUAL else self.markdown_edit
        locale = QLocale(current_language())
        selected = editor.textCursor().selectedText()
        words, characters = text_statistics(selected or editor.toPlainText())
        parts = [
            self.tr("Words: {count}").format(count=locale.toString(words)),
            self.tr("Characters: {count}").format(count=locale.toString(characters)),
        ]
        if selected:
            parts.insert(0, self.tr("Selection"))
        elif words:
            minutes = max(1, round(words / READING_WORDS_PER_MINUTE))
            parts.append(self.tr("Reading time: {minutes} min").format(minutes=locale.toString(minutes)))
        self.counter_label.setText("  ·  ".join(parts))

    def _on_code_block(self):
        self.visual_edit.make_code_block()
        self.visual_edit.setFocus()

    # ------------------------------------------------------------------ #
    # Estado da UI
    # ------------------------------------------------------------------ #
    def _update_toolbar_state(self, index=None):
        # Formatação habilitada apenas na aba Visual; as de bloco, também
        # fora de tabelas. "Inserir tabela" funciona nas duas abas.
        if index is None:
            index = self.tabs.currentIndex()
        visual = index == TAB_VISUAL
        in_table = visual and self.visual_edit.textCursor().currentTable() is not None
        for action in self.format_actions:
            action.setEnabled(visual and not (in_table and action in self.block_actions))
        self.act_draw_table.setEnabled(visual)
        self.act_image.setEnabled(visual and not in_table)
        for action in getattr(self, "align_actions", {}).values():  # o menu Tabela vem depois
            action.setEnabled(in_table)
        for name in ("act_footnote", "act_formula", "act_abbreviations"):
            if hasattr(self, name):
                getattr(self, name).setEnabled(visual)

    def _sync_format_state(self, *_):
        """Acende os botões cuja formatação está ativa sob o cursor."""
        cursor = self.visual_edit.textCursor()
        char_fmt = self.visual_edit.currentCharFormat()
        block_fmt = cursor.blockFormat()
        heading = block_fmt.headingLevel()
        table = cursor.currentTable()
        in_table_header = table is not None and table.cellAt(cursor).row() == 0

        # Em títulos e no cabeçalho de tabelas o negrito é implícito; não
        # acende o botão Negrito.
        self.act_bold.setChecked(
            heading == 0
            and not in_table_header
            and char_fmt.fontWeight() > QFont.Weight.Normal
        )
        self.act_italic.setChecked(char_fmt.fontItalic())
        self.act_strike.setChecked(char_fmt.fontStrikeOut())
        self.act_highlight.setChecked(is_highlight(char_fmt))
        self.act_link.setChecked(char_fmt.isAnchor())
        for level, action in self.act_headings.items():
            action.setChecked(heading == level)

        current_list = cursor.currentList()
        is_task = current_list is not None and (
            block_fmt.marker() != QTextBlockFormat.MarkerType.NoMarker
        )
        is_numbered = current_list is not None and (
            current_list.format().style() == QTextListFormat.Style.ListDecimal
        )
        self.act_task.setChecked(is_task)
        self.act_numbered.setChecked(is_numbered and not is_task)
        self.act_bullet.setChecked(
            current_list is not None and not is_task and not is_numbered
        )
        self.act_quote.setChecked(block_fmt.leftMargin() >= QUOTE_MARGIN)
        self.act_code.setChecked(block_fmt.nonBreakableLines())
        self._update_toolbar_state()

    def changeEvent(self, event):
        if event.type() == QEvent.Type.LanguageChange and hasattr(self, "tabs"):
            self._retranslate_ui()
        # Troca de tema (claro/escuro): redesenha os ícones com a nova paleta.
        if event.type() in (
            QEvent.Type.PaletteChange,
            QEvent.Type.ApplicationPaletteChange,
            QEvent.Type.StyleChange,
        ):
            if hasattr(self, "toolbar"):
                self.toolbar.update()
                for button in self.toolbar.findChildren(QWidget):
                    button.update()
            if hasattr(self, "markdown_highlighter") and hasattr(self, "visual_edit"):
                self._recolor_markdown()
        super().changeEvent(event)

    def _recolor_markdown(self):
        """Refaz as cores das duas abas com o tema novo (sem marcar alteração)."""
        syncing = self._syncing
        self._syncing = True
        try:
            self.markdown_highlighter.update_colors()
            self.markdown_highlighter.rehighlight()
            self.visual_edit.code_highlighter.update_colors()
            self.visual_edit.code_highlighter.rehighlight()
            self.visual_edit.refresh_formulas()
        finally:
            self._syncing = syncing

    def _update_title(self):
        name = self.current_path if self.current_path else self.tr("Untitled")
        marker = "*" if self._dirty else ""
        self.setWindowTitle(f"{marker}{name} — {APP_NAME}")

    def _on_text_changed(self):
        # Ignora alterações programáticas feitas durante a sincronização/abertura.
        if self._syncing or self._dirty:
            return
        self._dirty = True
        self._update_title()

    def _mark_clean(self):
        self._dirty = False
        self._update_title()

    # ------------------------------------------------------------------ #
    # Menu Arquivo
    # ------------------------------------------------------------------ #
    def open_file(self):
        if not self.maybe_save(self.tr("Do you want to save before opening another document?")):
            return
        path, _ = QFileDialog.getOpenFileName(
            self,
            self.tr("Open Markdown File"),
            "",
            "Markdown (*.md *.markdown *.txt);;" + self.tr("All files (*)"),
        )
        if not path:
            return
        self.load_path(path)

    def load_path(self, path):
        """Carrega um arquivo Markdown nas duas abas.

        Usado tanto pelo menu Arquivo > Abrir quanto pelo caminho recebido na
        linha de comando (ex.: "Abrir com" do gerenciador de arquivos, via o
        `%f` do brmark.desktop).
        """
        # Gerenciadores de arquivos podem entregar uma URL file:// em vez de
        # um caminho local; normaliza antes de abrir.
        if path.startswith("file://"):
            from PyQt6.QtCore import QUrl

            path = QUrl(path).toLocalFile()

        try:
            with open(path, "r", encoding="utf-8") as fh:
                raw = fh.read()
        except OSError as exc:
            QMessageBox.critical(self, self.tr("Error opening file"), str(exc))
            return False

        self.current_path = path
        self.visual_edit.base_dir = os.path.dirname(os.path.abspath(path))

        # Carrega o conteúdo nas duas abas: código bruto e texto rico.
        self._syncing = True
        try:
            self.markdown_edit.setPlainText(raw)
            self.visual_edit.set_html_document(self._markdown_to_html(raw))
        finally:
            self._syncing = False

        self._mark_clean()
        self._follow_document_folder(path)
        return True

    def save_file(self):
        if not self.current_path:
            return self.save_file_as()
        return self._write_markdown(self.current_path)

    def save_file_as(self):
        path, _ = QFileDialog.getSaveFileName(
            self,
            self.tr("Save As"),
            self.current_path or self.tr("untitled") + ".md",
            "Markdown (*.md *.markdown);;" + self.tr("All files (*)"),
        )
        if not path:
            return False
        if not re.search(r"\.[A-Za-z0-9]+$", path):
            path += ".md"
        self.current_path = path
        old_dir = self.visual_edit.base_dir
        new_dir = os.path.dirname(os.path.abspath(path))
        if old_dir and os.path.normpath(old_dir) != os.path.normpath(new_dir):
            self._copy_document_images(old_dir, new_dir)
        self.visual_edit.base_dir = new_dir
        ok = self._write_markdown(path)
        self._update_title()
        self._follow_document_folder(path)
        return ok

    def _copy_document_images(self, old_dir, new_dir):
        """Salvar Como em outra pasta: copia as imagens locais do documento,
        mantendo os caminhos relativos (o documento continua mostrando-as).
        Arquivos diferentes que já existam na pasta nova não são substituídos."""
        html = new_markdown().convert(self._current_markdown())
        skipped = []
        try:
            for image in BeautifulSoup(html, "html.parser").find_all("img", src=True):
                url = QUrl(image["src"])
                if image["src"].startswith("/") or not url.isRelative():
                    continue
                source = os.path.normpath(os.path.join(old_dir, url.path()))
                target = os.path.normpath(os.path.join(new_dir, url.path()))
                if source == target or not os.path.isfile(source) or not _is_inside(target, new_dir):
                    continue
                if os.path.exists(target):
                    if not filecmp.cmp(source, target, shallow=False):
                        skipped.append(url.path())
                    continue
                os.makedirs(os.path.dirname(target), exist_ok=True)
                shutil.copy2(source, target)
        except OSError as exc:
            QMessageBox.warning(self, self.tr("Images not copied"), str(exc))
            return
        if skipped:
            QMessageBox.warning(
                self,
                self.tr("Images not copied"),
                self.tr(
                    "Different files with these names already exist in the new folder; "
                    "they were not replaced:"
                )
                + "\n\n" + "\n".join(skipped),
            )

    # ------------------------------------------------------------------ #
    # Exportar
    # ------------------------------------------------------------------ #
    def _sync_visual(self):
        """Na aba Markdown, atualiza a aba Visual antes de exportar."""
        if self.tabs.currentIndex() != TAB_MARKDOWN:
            return
        self._syncing = True
        try:
            self.visual_edit.set_html_document(
                self._markdown_to_html(self.markdown_edit.toPlainText())
            )
        finally:
            self._syncing = False

    def _export_title(self):
        """Título do documento exportado: o 1º título, ou o nome do arquivo."""
        block = self.visual_edit.document().begin()
        while block.isValid():
            if block.blockFormat().headingLevel() and block.text().strip():
                return block.text().strip()
            block = block.next()
        if self.current_path:
            return os.path.splitext(os.path.basename(self.current_path))[0]
        return self.tr("Document")

    def export_file(self, kind):
        """Exporta o conteúdo da aba Visual como PDF ou HTML."""
        self._sync_visual()
        extension, label = {
            "pdf": (".pdf", self.tr("PDF document (*.pdf)")),
            "html": (".html", self.tr("HTML page (*.html *.htm)")),
        }[kind]
        if self.current_path:
            suggestion = os.path.splitext(self.current_path)[0] + extension
        else:
            suggestion = os.path.join(os.path.expanduser("~"), self.tr("untitled") + extension)
        path, _ = QFileDialog.getSaveFileName(
            self,
            self.tr("Export as PDF") if kind == "pdf" else self.tr("Export as HTML"),
            suggestion,
            label + ";;" + self.tr("All files (*)"),
        )
        if not path:
            return False
        if not os.path.splitext(path)[1]:
            path += extension
        title = self._export_title()
        try:
            if kind == "pdf":
                if os.path.exists(path):
                    os.remove(path)
                export_pdf(self.visual_edit.document(), path, title)
                if not os.path.exists(path):
                    raise OSError(self.tr("Could not save the PDF to {path}").format(path=path))
            else:
                markdown_text = self._html_to_markdown(self.visual_edit.annotated_html())
                page = markdown_to_export_html(
                    markdown_text, title,
                    source_dir=self.visual_edit.base_dir,
                    target_dir=os.path.dirname(os.path.abspath(path)),
                )
                with open(path, "w", encoding="utf-8") as fh:
                    fh.write(page)
        except OSError as exc:
            QMessageBox.critical(self, self.tr("Export error"), str(exc))
            return False
        self.statusBar().showMessage(self.tr("Exported to {path}").format(path=path), 5000)
        return True

    def _current_markdown(self):
        """Obtém o Markdown atual respeitando qual aba está ativa."""
        if self.tabs.currentIndex() == TAB_VISUAL:
            return self._html_to_markdown(self.visual_edit.annotated_html())
        return self.markdown_edit.toPlainText()

    def _write_markdown(self, path):
        text = self._current_markdown()
        try:
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(text)
        except OSError as exc:
            QMessageBox.critical(self, self.tr("Error saving file"), str(exc))
            return False
        self.statusBar().showMessage(self.tr("Saved to {path}").format(path=path), 4000)
        self._mark_clean()
        return True

    def show_about(self):
        QMessageBox.about(
            self,
            self.tr("About {app}").format(app=APP_NAME),
            (
                f"<h2>{APP_NAME}</h2>"
                f"<p><b>{self.tr('Version:')}</b> {APP_VERSION}</p>"
                f"<p><b>{self.tr('Author:')}</b> {APP_AUTHOR}</p>"
                f"<p><b>{self.tr('License:')}</b> {APP_LICENSE}</p>"
                f"<p>{self.tr('Bidirectional Markdown editor (WYSIWYG).')}</p>"
            ),
        )

    # ------------------------------------------------------------------ #
    # Proteção contra perda de dados
    # ------------------------------------------------------------------ #
    def maybe_save(self, question=None):
        """Com alterações não salvas, oferece salvar/descartar.

        Devolve True se pode seguir (salvou ou descartou) e False se o
        usuário cancelou. Usado ao fechar e ao abrir outro documento.
        """
        if not self._dirty:
            return True

        box = QMessageBox(self)
        box.setIcon(QMessageBox.Icon.Warning)
        box.setWindowTitle(self.tr("Unsaved changes"))
        box.setText(self.tr("The document has unsaved changes."))
        box.setInformativeText(question or self.tr("Do you want to save before closing?"))

        save_btn = box.addButton(self.tr("Save"), QMessageBox.ButtonRole.AcceptRole)
        save_as_btn = box.addButton(self.tr("Save As..."), QMessageBox.ButtonRole.AcceptRole)
        discard_btn = box.addButton(self.tr("Discard"), QMessageBox.ButtonRole.DestructiveRole)
        box.addButton(self.tr("Cancel"), QMessageBox.ButtonRole.RejectRole)
        box.setDefaultButton(save_btn)
        box.exec()
        clicked = box.clickedButton()

        if clicked is save_btn:
            return bool(self.save_file())
        if clicked is save_as_btn:
            return bool(self.save_file_as())
        # Descartar segue; Cancelar (ou fechar o diálogo) não.
        return clicked is discard_btn

    def closeEvent(self, event):
        """Ao fechar com alterações não salvas, oferece salvar/descartar."""
        if not self.maybe_save():
            event.ignore()
            return
        for search in list(self._searches):
            search.cancelled = True
            search.wait(2000)
        app_settings().setValue("windowState", self.saveState())
        event.accept()


def load_app_icon():
    """Localiza o ícone do BrMark (tema instalado ou arquivo local)."""
    # 1) Tema de ícones do sistema (após instalação via deploy.sh).
    icon = QIcon.fromTheme(APP_ICON_NAME)
    if not icon.isNull():
        return icon
    # 2) Arquivo ao lado do script (execução local) ou caminho instalado.
    candidates = [
        os.path.join(os.path.dirname(os.path.abspath(__file__)), "brmark.svg"),
        "/usr/share/icons/hicolor/scalable/apps/brmark.svg",
    ]
    for path in candidates:
        if os.path.exists(path):
            return QIcon(path)
    return QIcon()


def main():
    app = QApplication(sys.argv)
    app.setApplicationName(APP_NAME)
    app.setApplicationDisplayName(APP_NAME)
    # Permite ao Wayland associar a janela ao ícone declarado no arquivo .desktop.
    app.setDesktopFileName(APP_ICON_NAME)
    app.setWindowIcon(load_app_icon())
    # Idioma: o salvo, ou (na primeira execução) o do sistema.
    apply_language(startup_language())
    window = BrMarkWindow()
    # Arquivo passado na linha de comando (ex.: "Abrir com" do gerenciador de
    # arquivos, via o %f do brmark.desktop). app.arguments() já vem sem as
    # opções internas do Qt.
    args = [a for a in app.arguments()[1:] if not a.startswith("-")]
    if args:
        window.load_path(args[0])
    window.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()

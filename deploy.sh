#!/usr/bin/env bash
#
# deploy.sh - Instalador do BrMark
#
# Deve ser executado como root (sudo ./deploy.sh).
# Instala o software, registra o ícone (categoria editor de texto) e adiciona
# a entrada ao menu Iniciar na categoria "Desenvolvimento".
#
# Desinstalação: sudo ./deploy.sh --uninstall
#
set -euo pipefail

APP_NAME="brmark"
DISPLAY_NAME="BrMark"

# Diretórios de instalação (padrão FHS / freedesktop.org).
LIB_DIR="/usr/lib/${APP_NAME}"
BIN_PATH="/usr/bin/${APP_NAME}"
DESKTOP_DIR="/usr/share/applications"
DESKTOP_FILE="${DESKTOP_DIR}/${APP_NAME}.desktop"
ICON_DIR="/usr/share/icons/hicolor/scalable/apps"
ICON_FILE="${ICON_DIR}/${APP_NAME}.svg"

# Diretório onde este script reside.
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

require_root() {
    if [[ "${EUID}" -ne 0 ]]; then
        echo "Erro: este script deve ser executado como root (use: sudo $0)" >&2
        exit 1
    fi
}

refresh_caches() {
    # Atualiza cache de ícones e banco de dados de aplicativos do menu.
    if command -v gtk-update-icon-cache >/dev/null 2>&1; then
        gtk-update-icon-cache -f -t /usr/share/icons/hicolor >/dev/null 2>&1 || true
    fi
    if command -v update-desktop-database >/dev/null 2>&1; then
        update-desktop-database "${DESKTOP_DIR}" >/dev/null 2>&1 || true
    fi
}

uninstall() {
    echo ">> Removendo ${DISPLAY_NAME}..."
    rm -rf "${LIB_DIR}"
    rm -f "${BIN_PATH}"
    rm -f "${DESKTOP_FILE}"
    rm -f "${ICON_FILE}"
    refresh_caches
    echo ">> ${DISPLAY_NAME} removido com sucesso."
}

install_deps() {
    echo ">> Instalando dependências do sistema..."
    # Pacotes disponíveis nos repositórios do Debian. ATENÇÃO: 'markdownify' não
    # está empacotado no Debian, por isso é instalado via pip mais adiante.
    # Também instalamos python3-pip para garantir o fallback do pip.
    if command -v apt-get >/dev/null 2>&1; then
        apt-get update -qq || true
        # Instala pacote a pacote: um pacote ausente não impede os demais.
        # qt6-svg-plugins fornece o motor de ícones SVG (libqsvgicon.so),
        # necessário para exibir o ícone da janela a partir do brmark.svg.
        # python3-pygments colore os blocos de código (sem ele, ficam sem cores).
        for pkg in python3 python3-pyqt6 qt6-svg-plugins python3-markdown python3-bs4 python3-pygments python3-pip; do
            apt-get install -y "${pkg}" >/dev/null 2>&1 \
                && echo "   apt: ${pkg} OK" \
                || echo "   apt: ${pkg} indisponível (será resolvido via pip se necessário)"
        done
    fi

    # Resolve via pip qualquer dependência que ainda não importe (ex.: markdownify).
    ensure_python_deps
}

# Mapeia "nome do módulo Python" -> "pacote pip" para o que estiver faltando.
ensure_python_deps() {
    echo ">> Verificando dependências Python (por importação real)..."
    local missing=()
    python3 -c "import PyQt6"      2>/dev/null || missing+=("PyQt6")
    python3 -c "import markdown"   2>/dev/null || missing+=("markdown")
    python3 -c "import bs4"        2>/dev/null || missing+=("beautifulsoup4")
    python3 -c "import markdownify" 2>/dev/null || missing+=("markdownify")
    python3 -c "import pygments"    2>/dev/null || missing+=("Pygments")
    # ziamath desenha as fórmulas LaTeX (não há pacote no Debian: vem do pip).
    python3 -c "import ziamath"     2>/dev/null || missing+=("ziamath")

    if [[ ${#missing[@]} -eq 0 ]]; then
        echo ">> Todas as dependências Python já estão presentes."
        return 0
    fi

    echo ">> Instalando via pip: ${missing[*]}"
    local pip_cmd=""
    if command -v pip3 >/dev/null 2>&1; then
        pip_cmd="pip3"
    elif python3 -m pip --version >/dev/null 2>&1; then
        pip_cmd="python3 -m pip"
    fi

    if [[ -n "${pip_cmd}" ]]; then
        # --break-system-packages é necessário em Python gerenciado pelo sistema
        # (PEP 668); cai para o modo tradicional caso a flag não seja suportada.
        ${pip_cmd} install --break-system-packages "${missing[@]}" \
            || ${pip_cmd} install "${missing[@]}" || true
    else
        echo "ERRO: pip indisponível para instalar: ${missing[*]}" >&2
    fi

    # Verificação final: a app não funciona sem estas importações. Pygments e
    # ziamath são opcionais (cores do código, desenho das fórmulas): faltar
    # só gera um aviso.
    if python3 -c "import PyQt6, markdown, bs4, markdownify" 2>/dev/null; then
        echo ">> Dependências Python OK."
        python3 -c "import pygments" 2>/dev/null \
            || echo "AVISO: Pygments ausente; os blocos de código ficarão sem cores." >&2
        python3 -c "import ziamath" 2>/dev/null \
            || echo "AVISO: ziamath ausente; as fórmulas aparecerão como código LaTeX." >&2
        return 0
    fi
    echo "ERRO: dependências ainda ausentes após a instalação:" >&2
    echo "      ${missing[*]}" >&2
    echo "      Instale-as manualmente antes de executar o BrMark." >&2
    return 1
}

install_app() {
    echo ">> Instalando arquivos da aplicação em ${LIB_DIR}..."
    install -d "${LIB_DIR}"
    install -m 0644 "${SCRIPT_DIR}/brmark.py" "${LIB_DIR}/brmark.py"
    # Distribui a licença junto da aplicação (requisito da GPL).
    [[ -f "${SCRIPT_DIR}/LICENSE" ]] && install -m 0644 "${SCRIPT_DIR}/LICENSE" "${LIB_DIR}/LICENSE"
    [[ -f "${SCRIPT_DIR}/README.md" ]] && install -m 0644 "${SCRIPT_DIR}/README.md" "${LIB_DIR}/README.md"

    # Traduções compiladas (.qm): o BrMark lista no menu Arquivo → Idiomas o
    # que estiver em ${LIB_DIR}/locales. A pasta é recriada para que um idioma
    # removido do projeto não continue aparecendo após reinstalar.
    echo ">> Instalando traduções em ${LIB_DIR}/locales..."
    rm -rf "${LIB_DIR}/locales"
    install -d "${LIB_DIR}/locales"
    local qm found=0
    for qm in "${SCRIPT_DIR}"/locales/brmark_*.qm; do
        [[ -f "${qm}" ]] || continue
        install -m 0644 "${qm}" "${LIB_DIR}/locales/"
        echo "   $(basename "${qm}")"
        found=1
    done
    if [[ "${found}" -eq 0 ]]; then
        echo "   AVISO: nenhum locales/brmark_*.qm encontrado; o BrMark ficará em inglês." >&2
        echo "          Gere-os com: lrelease locales/*.ts (pacote qt6-l10n-tools)" >&2
    fi

    echo ">> Criando executável em ${BIN_PATH}..."
    cat > "${BIN_PATH}" <<EOF
#!/usr/bin/env bash
exec python3 "${LIB_DIR}/brmark.py" "\$@"
EOF
    chmod 0755 "${BIN_PATH}"

    echo ">> Instalando ícone em ${ICON_FILE}..."
    install -d "${ICON_DIR}"
    install -m 0644 "${SCRIPT_DIR}/brmark.svg" "${ICON_FILE}"

    echo ">> Instalando entrada de menu em ${DESKTOP_FILE}..."
    install -d "${DESKTOP_DIR}"
    install -m 0644 "${SCRIPT_DIR}/brmark.desktop" "${DESKTOP_FILE}"

    refresh_caches
}

main() {
    require_root

    if [[ "${1:-}" == "--uninstall" || "${1:-}" == "-u" ]]; then
        uninstall
        exit 0
    fi

    echo "=== Instalador do ${DISPLAY_NAME} ==="
    install_deps
    install_app
    echo
    echo "=== ${DISPLAY_NAME} instalado com sucesso! ==="
    echo "Inicie pelo menu (categoria Desenvolvimento) ou execute: ${APP_NAME}"
}

main "$@"

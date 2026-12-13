# BrMark

**Editor Markdown Bidirecional (WYSIWYG)**

BrMark é um editor de texto para desktop com sincronização bidirecional entre
uma visualização *Rich Text* (WYSIWYG) e o código-fonte Markdown, inspirado no
fluxo de trabalho de abas do Microsoft FrontPage.

- **Versão:** 1.5
- **Autor:** Anderson Marques
- **Licença:** [GPL v3](LICENSE)

---

## Recursos

- **Duas abas sincronizadas:**
  - **Visual** — editor de texto rico (`QTextEdit`); a barra de ferramentas
    aplica formatações ao cursor.
  - **Markdown** — código-fonte puro (`QPlainTextEdit`) em fonte monoespaçada,
    com **realce de sintaxe** (só visualização: o arquivo salvo não tem cores).
- **Sincronização automática** ao trocar de aba:
  - Visual → Markdown (via `markdownify`).
  - Markdown → Visual (via `markdown`, com extensões `extra` e `sane_lists`).
- **Barra de formatação** no estilo LibreOffice, com ícones *duotone* que se
  adaptam ao tema claro/escuro e dicas com o nome da função ao pairar o mouse:
  Negrito, Itálico, Tachado, Título 1/2/3, lista com marcadores, lista
  numerada, lista de tarefas, citação e bloco de código (habilitada apenas na
  aba Visual). Os botões ficam acesos conforme a formatação sob o cursor.
- **Menu Arquivo:** Abrir, Salvar e Salvar Como (formato Markdown),
  **Exportar → Como PDF / Como HTML**, que exporta o conteúdo da aba Visual
  (PDF A4 com páginas numeradas; HTML completo com estilo próprio), e
  **Idiomas**.
- **Vários idiomas:** na primeira execução o BrMark usa o idioma do sistema,
  se houver tradução para ele (senão, inglês), e guarda a escolha. Para trocar,
  use **Arquivo → Idiomas**: a interface muda na hora. Traduções incluídas
  (pasta `locales/`): alemão, chinês simplificado, coreano, espanhol,
  francês, holandês, inglês, italiano, japonês, polonês, português (Brasil)
  e russo.
- **Menu Tabela** (também na barra de ferramentas):
  - **Inserir tabela...** — escolha linhas e colunas; a tabela aparece na
    posição do cursor (na aba Markdown, insere o esqueleto em texto).
  - **Desenhar tabela** — o cursor vira um lápis: arraste fora de uma tabela
    para criar uma célula; dentro dela, arraste na horizontal para criar uma
    linha ou na vertical para criar uma coluna. Clique fora (ou Esc) para sair.
  - Nas células: **Tab** vai para a próxima (na última, cria uma linha nova)
    e **Shift+Tab** volta. Não há quebra de linha dentro da célula, porque o
    formato de tabela do Markdown não permite.
  - Botão direito sobre a tabela: excluir linha, coluna ou a tabela inteira.
  - Salvas como tabelas Markdown (estilo GitHub), com colunas alinhadas no
    código; a primeira linha é o cabeçalho e o alinhamento das colunas
    (`:---:`, `---:`) é preservado.
- **Menu Inserir:** link, imagem, nota de rodapé (Ctrl+Alt+F), fórmula
  (Ctrl+M) e abreviações. **Menu Exibir:** barra lateral e modo foco.
- **Barra lateral** (Ctrl+Shift+L): árvore com os documentos da pasta,
  **busca** em todos eles e **sumário** dos títulos (clique para ir até eles).
- **Contador** na barra de status: palavras, caracteres e tempo de leitura
  (ou os da seleção). **Modo foco** (F8): esmaece tudo menos o parágrafo atual.
- **Marca-texto** `==texto==` (Ctrl+Shift+H).
- **Notas de rodapé**, **listas de definição** e **abreviações** (com o
  significado ao passar o mouse), mantidas intactas no arquivo.
- **Fórmulas LaTeX** `$...$` e `$$...$$`, desenhadas na aba Visual pelo
  `ziamath` (sem navegador embutido) e editadas num diálogo com prévia.
- **Menu Sobre** com as informações do software.
- **Formatação automática** (como no Typora/Notion): digitar `# `, `- `, `1. `,
  `[ ] `, `> `, ` ```python `, `---`, `| A | B |`, `**negrito**`, `*itálico*`, `~~tachado~~`,
  `` `código` `` ou `[texto](endereço)` na aba Visual já formata; Ctrl+Z
  logo depois devolve o texto literal.
- **Blocos de código coloridos** conforme a linguagem (Pygments), como no
  Typora: digite ` ```python ` + Enter, clique na etiqueta no canto do bloco ou
  use o botão direito → **Linguagem do bloco de código...**. A linguagem vai
  para o arquivo (` ```python `); sem linguagem, o bloco fica sem cores. O
  código também é colorido na aba Markdown e nas exportações (PDF e HTML).
- **Imagens**: colar um print (Ctrl+V), arrastar arquivos ou usar o botão
  **Inserir imagem**; ficam na pasta `imagens/` ao lado do `.md` (o nome da
  pasta segue o idioma da interface: `images/`, `bilder/`...) e aparecem
  ajustadas à janela. Botão direito: descrição, abrir, remover.
- **Links** (`[texto](endereço)`): botão de corrente ou **Ctrl+K** para inserir
  ou editar; **Ctrl+clique** abre; botão direito para editar, abrir ou remover.
- **Colar limpo:** ao colar ou arrastar conteúdo (de páginas web, LibreOffice
  etc.), fica só o que o Markdown guarda (negrito, itálico, tachado, links,
  títulos, listas, citação, código e tabelas). Cores, fontes, tamanhos,
  imagens e tags HTML escritas como texto são descartados. Dentro de uma
  célula de tabela, só texto numa linha com negrito, itálico, tachado e links.
- Tratamento de *edge cases*: limpeza dos metadados HTML do Qt e sanitização de
  quebras de linha múltiplas para evitar espaçamento excessivo.

---

## Ambiente e Stack

| Categoria | Tecnologia |
| :--- | :--- |
| Linguagem | Python 3.11+ |
| Framework UI | PyQt6 |
| HTML → Markdown | `markdownify` (+ `beautifulsoup4`) |
| Markdown → HTML | `markdown` |
| Realce de código | `Pygments` (opcional: sem ele, os blocos ficam sem cores) |
| Fórmulas | `ziamath` (opcional, via pip: sem ele, aparece o código LaTeX) |
| Idiomas | `QTranslator` do Qt (`locales/*.ts` → `*.qm`) |
| OS alvo | Debian 13 (Trixie) / Br OS 13.4 |

---

## Instalação

### Instalação no sistema (recomendado)

O script de *deploy* deve ser executado como **root**. Ele instala as
dependências, registra o ícone e adiciona a entrada ao menu (categoria
*Desenvolvimento*):

```bash
sudo ./deploy.sh
```

Após a instalação, inicie pelo menu de aplicativos ou execute:

```bash
brmark
```

Para **desinstalar**:

```bash
sudo ./deploy.sh --uninstall
```

### Execução local (sem instalar)

Crie um ambiente virtual e instale as dependências:

```bash
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python brmark.py
```

---

## Desenvolvimento

Para rodar e testar não é preciso nada além da seção anterior. Para **alterar
textos da interface ou traduções**, instale também (só na máquina de
desenvolvimento; quem instala o BrMark recebe os `.qm` prontos):

```bash
sudo apt install qt6-l10n-tools
```

| Ferramenta | Origem | Uso |
| :--- | :--- | :--- |
| `lrelease` | `qt6-l10n-tools` (`/usr/lib/qt6/bin/lrelease`) | Compila `locales/*.ts` → `*.qm` |
| `pylupdate6` | PyQt6 do `.venv` (ou `pyqt6-dev-tools` no sistema) | Extrai os textos do `brmark.py` para os `.ts` |
| Qt Linguist (opcional) | `linguist-qt6` | Editor visual dos `.ts` |

Os textos no código ficam em inglês, dentro de `self.tr("...")` ou
`translate("Contexto", "...")`, com partes variáveis via `.format()` (o
extrator não lê f-strings). Depois de mexer neles, atualize todos os idiomas
de uma vez:

```bash
.venv/bin/pylupdate6 brmark.py $(printf -- '-ts %s ' locales/*.ts)
```

```bash
/usr/lib/qt6/bin/lrelease locales/*.ts
```

O primeiro comando mantém as traduções existentes e marca os textos novos como
`unfinished`; traduza-os nos `.ts` e compile (a saída do `lrelease` deve dizer
"0 unfinished"). Ao traduzir, mantenha os marcadores `{folder}`, `{path}` etc.,
as quebras de linha e um `&` por item de menu (em chinês, japonês e coreano no
estilo `文件(&F)`). Para um **idioma novo**, gere `locales/brmark_<idioma>_<PAÍS>.ts`
com o `pylupdate6`, traduza tudo (no contexto `LanguageName`, o texto
"English (United States)" recebe o nome do idioma escrito nele mesmo, que é o
que aparece em **Arquivo → Idiomas**) e compile. Detalhes na seção 14 do
`specs.md`.

---

## Uso

1. Escreva ou cole texto na aba **Visual** e formate com a barra de ferramentas.
2. Troque para a aba **Markdown** para ver/editar o código-fonte gerado.
3. Volte para a aba **Visual** para renderizar o Markdown como texto rico.
4. Use **Arquivo → Abrir / Salvar / Salvar Como** para gerenciar arquivos `.md`.

> A tradução acontece no momento em que você troca de aba.

---

## Estrutura do projeto

```
brmark/
├── brmark.py          # Aplicação principal (PyQt6)
├── requirements.txt   # Dependências Python
├── brmark.svg         # Ícone do aplicativo
├── brmark.desktop     # Entrada de menu (freedesktop.org)
├── locales/           # Traduções: brmark_<idioma>.ts (fonte) e .qm (compilado)
├── deploy.sh          # Instalador/desinstalador (root)
├── README.md          # Este arquivo
└── LICENSE            # Texto completo da GPL v3
```

---

## Licença

Este programa é software livre: você pode redistribuí-lo e/ou modificá-lo sob os
termos da **GNU General Public License versão 3**, conforme publicada pela Free
Software Foundation. Consulte o arquivo [LICENSE](LICENSE) para o texto completo.

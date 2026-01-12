library(shiny)
library(bslib)
library(dplyr)
library(DT)
library(ggplot2)
library(plotly)
library(corrplot)
library(readxl)
library(readr)
library(tidyr)
library(caret)
library(writexl)

options(shiny.maxRequestSize = 100 * 1024^2)

# --- FONCTIONS UTILITAIRES ---

get_mode <- function(v) {
  uniqv <- unique(na.omit(v))
  if (length(uniqv) == 0) return(NA)
  uniqv[which.max(tabulate(match(v, uniqv)))]
}

winsorize <- function(x, prob = 0.05) {
  if (!is.numeric(x)) return(x)
  q <- quantile(x, probs = c(prob, 1 - prob), na.rm = TRUE)
  x[x < q[1]] <- q[1]
  x[x > q[2]] <- q[2]
  return(x)
}

impute_kmeans <- function(data, n_clusters = 3) {
  numeric_cols <- sapply(data, is.numeric)
  data_numeric <- data[, numeric_cols, drop = FALSE]
  if (ncol(data_numeric) == 0) return(data)
  has_na <- apply(data_numeric, 1, function(x) any(is.na(x)))
  if (!any(has_na)) return(data)
  
  complete_data <- data_numeric[!has_na, , drop = FALSE]
  if (nrow(complete_data) < n_clusters * 2) {
    for (col in names(data_numeric)) data[[col]][is.na(data[[col]])] <- mean(data[[col]], na.rm = TRUE)
    return(data)
  }
  
  tryCatch({
    set.seed(123)
    kmeans_model <- kmeans(complete_data, centers = n_clusters, nstart = 5)
    centers <- kmeans_model$centers
    for (i in which(has_na)) {
      row_data <- data_numeric[i, ]
      non_na_cols <- !is.na(row_data)
      if (sum(non_na_cols) > 0) {
        distances <- apply(
          centers[, non_na_cols, drop = FALSE], 1,
          function(center) sqrt(sum((as.numeric(row_data[non_na_cols]) - center)^2))
        )
        closest_cluster <- which.min(distances)
        na_cols <- is.na(row_data)
        data[i, names(data_numeric)[na_cols]] <- centers[closest_cluster, na_cols]
      } else {
        for (col in names(data_numeric)) if (is.na(data[i, col])) data[i, col] <- mean(data[[col]], na.rm = TRUE)
      }
    }
  }, error = function(e) {
    for (col in names(data_numeric)) data[[col]][is.na(data[[col]])] <- mean(data[[col]], na.rm = TRUE)
  })
  data
}

# --- PROFILAGE / QUALITÉ ---

profile_dataset <- function(df) {
  if (is.null(df)) return(NULL)
  n <- nrow(df)
  if (n == 0) return(data.frame())
  
  out <- lapply(names(df), function(col) {
    x <- df[[col]]
    na_pct <- round(mean(is.na(x)) * 100, 2)
    nunique <- dplyr::n_distinct(x, na.rm = TRUE)
    type <- paste(class(x), collapse = ",")
    
    if (is.numeric(x)) {
      x_no_na <- x[!is.na(x)]
      zero_pct <- if (length(x_no_na) > 0) round(mean(x_no_na == 0) * 100, 2) else NA_real_
      mn <- if (length(x_no_na) > 0) min(x_no_na) else NA_real_
      mx <- if (length(x_no_na) > 0) max(x_no_na) else NA_real_
      med <- if (length(x_no_na) > 0) median(x_no_na) else NA_real_
      sdv <- if (length(x_no_na) > 1) sd(x_no_na) else NA_real_
      iqr <- if (length(x_no_na) > 1) IQR(x_no_na) else NA_real_
      
      outlier_pct <- NA_real_
      if (length(x_no_na) >= 5) {
        q1 <- quantile(x_no_na, 0.25, na.rm = TRUE)
        q3 <- quantile(x_no_na, 0.75, na.rm = TRUE)
        i <- q3 - q1
        lo <- q1 - 1.5 * i
        hi <- q3 + 1.5 * i
        outlier_pct <- round(mean(x_no_na < lo | x_no_na > hi) * 100, 2)
      }
      
      data.frame(
        column = col,
        type = type,
        na_pct = na_pct,
        nunique = nunique,
        min = mn,
        median = med,
        max = mx,
        sd = sdv,
        iqr = iqr,
        zero_pct = zero_pct,
        outlier_pct = outlier_pct,
        top_levels = NA_character_,
        stringsAsFactors = FALSE
      )
    } else {
      x_no_na <- x[!is.na(x)]
      top_levels <- NA_character_
      if (length(x_no_na) > 0) {
        tab <- sort(table(as.character(x_no_na)), decreasing = TRUE)
        top_levels <- paste0(names(tab)[1:min(5, length(tab))], collapse = " | ")
      }
      data.frame(
        column = col,
        type = type,
        na_pct = na_pct,
        nunique = nunique,
        min = NA_real_,
        median = NA_real_,
        max = NA_real_,
        sd = NA_real_,
        iqr = NA_real_,
        zero_pct = NA_real_,
        outlier_pct = NA_real_,
        top_levels = top_levels,
        stringsAsFactors = FALSE
      )
    }
  })
  
  dplyr::bind_rows(out) %>% arrange(desc(na_pct), column)
}

compute_quality_issues <- function(profile_df, rules) {
  if (is.null(profile_df) || nrow(profile_df) == 0) return(data.frame())
  issues <- list()
  
  add_issue <- function(col, severity, rule, detail) {
    issues[[length(issues) + 1]] <<- data.frame(
      column = col,
      severity = severity,
      rule = rule,
      detail = detail,
      stringsAsFactors = FALSE
    )
  }
  
  for (i in seq_len(nrow(profile_df))) {
    row <- profile_df[i, ]
    col <- row$column
    
    if (!is.na(row$na_pct) && row$na_pct > rules$na_pct_thresh) {
      add_issue(col, "HIGH", "Missing values",
                paste0("na_pct=", row$na_pct, "% > ", rules$na_pct_thresh, "%"))
    }
    
    if (!is.na(row$nunique) && row$nunique <= rules$nunique_min) {
      add_issue(col, "MEDIUM", "Low cardinality",
                paste0("nunique=", row$nunique, " <= ", rules$nunique_min))
    }
    
    if (grepl("numeric", row$type, ignore.case = TRUE)) {
      if (!is.na(row$sd) && row$sd < rules$sd_min) {
        add_issue(col, "MEDIUM", "Near-zero variance",
                  paste0("sd=", round(row$sd, 6), " < ", rules$sd_min))
      }
    }
    
    if (grepl("numeric", row$type, ignore.case = TRUE)) {
      if (!is.na(row$outlier_pct) && row$outlier_pct > rules$outlier_pct_thresh) {
        add_issue(col, "LOW", "Outliers",
                  paste0("outlier_pct=", row$outlier_pct, "% > ", rules$outlier_pct_thresh, "%"))
      }
    }
  }
  
  out <- if (length(issues) == 0) data.frame() else dplyr::bind_rows(issues)
  if (nrow(out) == 0) return(out)
  out$severity <- factor(out$severity, levels = c("HIGH", "MEDIUM", "LOW"))
  out %>% arrange(severity, column)
}

quality_score <- function(profile_df, rules) {
  if (is.null(profile_df) || nrow(profile_df) == 0) return(NA_real_)
  na_pen <- pmin(profile_df$na_pct / rules$na_pct_thresh, 2)
  na_pen[is.na(na_pen)] <- 0
  
  nzv_pen <- rep(0, nrow(profile_df))
  num <- grepl("numeric", profile_df$type, ignore.case = TRUE)
  nzv_pen[num & !is.na(profile_df$sd)] <- ifelse(profile_df$sd[num & !is.na(profile_df$sd)] < rules$sd_min, 1, 0)
  
  out_pen <- rep(0, nrow(profile_df))
  out_pen[num & !is.na(profile_df$outlier_pct)] <- pmin(profile_df$outlier_pct[num & !is.na(profile_df$outlier_pct)] / rules$outlier_pct_thresh, 2)
  
  pen <- 0.55 * na_pen + 0.25 * out_pen + 0.20 * nzv_pen
  s <- 100 - 25 * mean(pmin(pen, 2), na.rm = TRUE)
  round(max(min(s, 100), 0), 1)
}

# --- UI ---

my_theme <- bs_theme(
  version = 5,
  primary = "#2c3e50",
  secondary = "#95a5a6",
  success = "#18bc9c",
  danger = "#e74c3c",
  base_font = font_google("Inter"),
  heading_font = font_google("Inter"),
  font_scale = 0.95
)

ui <- page_navbar(
  id = "navbar",
  title = "Projet Programmation web",
  theme = my_theme,
  tags$head(
    tags$style(HTML("
      html { font-size: 15px; }
      .card { border-radius: 14px; }

      .btn-bordeaux {
        background-color: #7B1E2B !important;
        border-color: #7B1E2B !important;
        color: #ffffff !important;
        font-weight: 700;
        border-radius: 12px;
        padding: 12px 14px;
      }
      .btn-bordeaux:hover,
      .btn-bordeaux:focus {
        background-color: #651823 !important;
        border-color: #651823 !important;
        color: #ffffff !important;
      }

      /* ---- AJOUT CSS Accueil ---- */
      .hero{
        padding: 56px 0;
        background: radial-gradient(1200px 600px at 10% 10%, rgba(123,30,43,.35), transparent 60%),
                    linear-gradient(135deg, #2c3e50 0%, #1f2d3a 55%, #0f1720 100%);
        color: #fff;
        border-bottom: 1px solid rgba(255,255,255,.10);
      }
      .hero-inner{
        max-width: 1200px;
        margin: 0 auto;
        padding: 0 18px;
        display: grid;
        grid-template-columns: 1.3fr 0.9fr;
        gap: 24px;
        align-items: center;
      }
      .hero h1{
        font-weight: 800;
        letter-spacing: -0.02em;
        margin-bottom: 12px;
      }
      .hero .lead{
        opacity: .92;
        font-size: 1.05rem;
        margin-bottom: 18px;
        max-width: 60ch;
      }
      .hero-actions{
        display: flex;
        gap: 10px;
        flex-wrap: wrap;
        margin-bottom: 10px;
      }
      .hero-hint{
        opacity: .75;
        margin-top: 6px;
        font-size: .95rem;
      }

      .kpi-grid{
        display: grid;
        grid-template-columns: 1fr 1fr;
        gap: 12px;
      }
      .kpi{
        background: rgba(255,255,255,.08);
        border: 1px solid rgba(255,255,255,.12);
        border-radius: 16px;
        padding: 14px 14px;
        backdrop-filter: blur(6px);
      }
      .kpi-title{
        font-size: .85rem;
        opacity: .85;
      }
      .kpi-value{
        font-size: 1.05rem;
        font-weight: 800;
        margin-top: 4px;
      }

      .container-xl{
        max-width: 1200px;
        margin: 0 auto;
        padding: 24px 18px 40px 18px;
      }
      .feature-card{
        border: 1px solid rgba(44,62,80,.10);
        box-shadow: 0 10px 30px rgba(15,23,32,.06);
      }
      .feature-card:hover{
        transform: translateY(-2px);
        transition: 160ms ease;
      }
      .soft-card{
        border: 1px solid rgba(44,62,80,.10);
        box-shadow: 0 10px 30px rgba(15,23,32,.05);
      }
    "))
  ),
  
  # ------------------ ACCUEIL (NOUVEAU) ------------------
  nav_panel(
    title = "Accueil",
    div(
      class = "hero",
      div(
        class = "hero-inner",
        div(
          class = "hero-left",
          tags$h1("Projet Programmation Web"),
          tags$p(
            class = "lead",
            "Une application dévellopé pour le cours de programmation web dans le but de nettoyer, explorer et auditer vos données (CSV/Excel) en quelques clics."
          ),
          div(
            class = "hero-actions",
            actionButton("go_etl", "Démarrer l'import et le traitement de donnée", class = "btn btn-bordeaux"),
            actionButton("go_eda", "Explorer les données", class = "btn btn-outline-light"),
            actionButton("go_quality", "Auditer la qualité des données", class = "btn btn-outline-light")
          ),
          tags$p(class = "hero-hint", "Astuce : commence par importer un fichier dans l’ETL.")
        ),
        div(
          class = "hero-right",
          div(
            class = "kpi-grid",
            div(class = "kpi", tags$div(class="kpi-title", "Import"), tags$div(class="kpi-value", "CSV / Excel")),
            div(class = "kpi", tags$div(class="kpi-title", "Pipeline"), tags$div(class="kpi-value", "Nettoyage + NA")),
            div(class = "kpi", tags$div(class="kpi-title", "EDA"), tags$div(class="kpi-value", "Plotly interactif")),
            div(class = "kpi", tags$div(class="kpi-title", "Qualité"), tags$div(class="kpi-value", "Score + Issues"))
          )
        )
      )
    ),
    
    div(
      class = "container-xl",
      layout_columns(
        card(
          class = "feature-card",
          card_header("1) Data Engineering"),
          card_body(
            tags$p("Importer, nettoyer, convertir des types, imputer les NA et exporter."),
            actionButton("go_etl_2", "Ouvrir l’ETL", class = "btn btn-bordeaux w-100")
          )
        ),
        card(
          class = "feature-card",
          card_header("2) Analyse Exploratoire"),
          card_body(
            tags$p("Histogrammes/barplots, scatter, corrélations et boxplots interactifs."),
            actionButton("go_eda_2", "Ouvrir l’EDA", class = "btn btn-bordeaux w-100")
          )
        ),
        card(
          class = "feature-card",
          card_header("3) Data Quality"),
          card_body(
            tags$p("Profilage colonnes, règles, issues, score qualité et exports CSV."),
            actionButton("go_quality_2", "Ouvrir Quality", class = "btn btn-bordeaux w-100")
          )
        ),
        col_widths = c(4, 4, 4)
      ),
      
      br(),
      
      card(
        class = "soft-card",
        card_header("Flux recommandé"),
        card_body(
          tags$ol(
            tags$li("ETL : importer un fichier, appliquer le pipeline et vérifier l’aperçu."),
            tags$li("EDA : explorer distributions, relations et corrélations."),
            tags$li("Quality : générer le profilage, analyser les issues et exporter.")
          )
        )
      )
    )
  ),
  
  # ------------------ 1. Data Engineering ------------------
  nav_panel(
    title = "1. Data Engineering",
    layout_sidebar(
      sidebar = sidebar(
        width = 350,
        title = "Pipeline ETL",
        fileInput("file", "Import Fichier", accept = c(".csv", ".xlsx", ".xls")),
        uiOutput("sheet_selector"),
        radioButtons("csv_sep", NULL, choices = c("," = ",", ";" = ";", "Tab" = "\t"), inline = TRUE),
        actionButton("load", "Charger", class = "btn-primary w-100"),
        hr(),
        
        accordion(
          open = FALSE,
          accordion_panel(
            "Nettoyage",
            checkboxInput("do_dedup", "Supprimer doublons", FALSE),
            checkboxInput("do_trim", "Trim Whitespace", FALSE),
            checkboxInput("do_drop_constant", "Supprimer colonnes constantes", FALSE),
            checkboxInput("do_drop_all_na", "Supprimer colonnes 100% NA", FALSE)
          ),
          accordion_panel(
            "Types & Valeurs",
            selectInput("col_convert", "Colonne :", choices = NULL),
            selectInput("type_convert", "Vers :", choices = c("Aucun"="none", "Num"="num", "Facteur"="fact", "Texte"="char")),
            actionButton("apply_conversion", "Convertir", class = "btn-sm btn-light w-100"),
            hr(),
            checkboxInput("do_replace_val", "Remplacer '?' par NA", FALSE),
            conditionalPanel("input.do_replace_val", textInput("val_to_replace", "Valeur", value = "?"))
          ),
          accordion_panel(
            "Imputation NA",
            selectInput(
              "na_treatment", "Stratégie :",
              choices = c("Aucune"="none", "Supprimer"="remove_all", "Simple (Moy/Mode)"="simple_impute", "K-means"="kmeans")
            ),
            conditionalPanel("input.na_treatment == 'kmeans'", numericInput("n_clusters", "K", 3))
          ),
          accordion_panel(
            "Feature Engineering",
            checkboxInput("do_winsorize", "Winsorization (Outliers)", FALSE),
            conditionalPanel("input.do_winsorize", sliderInput("win_prob", "Seuil", 0.01, 0.1, 0.05)),
            checkboxInput("do_log", "Log Transform (Log1p)", FALSE),
            helpText("Appliqué sur toutes les colonnes numériques (skewed)."),
            checkboxInput("do_scale", "Scaling (Z-score)", FALSE),
            checkboxInput("do_cor_remove", "Supprimer High Corr (>0.9)", FALSE)
          ),
          accordion_panel("Sélection", uiOutput("cols_to_remove_ui"))
        ),
        br(),
        
        actionButton("apply_all", "EXÉCUTER PIPELINE", class = "btn-bordeaux w-100", style="font-weight:bold;"),
        hr(),
        downloadButton("download_treated_csv", "Télécharger base traitée (CSV)", class = "btn-bordeaux w-100"),
        downloadButton("download_treated_xlsx", "Télécharger base traitée (Excel)", class = "btn-bordeaux w-100"),
        
        hr(),
        h6("Traçabilité"),
        actionButton("undo", "Undo (annuler dernière action)", class = "btn-outline-secondary w-100"),
        actionButton("reset_raw", "Revenir à RAW", class = "btn-outline-secondary w-100"),
        actionButton("save_version", "Sauver version", class = "btn-outline-secondary w-100"),
        selectInput("compare_version", "Comparer à la version :", choices = c("Aucune" = "none")),
        downloadButton("download_replay_script", "Exporter replay_pipeline.R", class = "btn-outline-secondary w-100")
      ),
      
      navset_card_tab(
        nav_panel(
          "Aperçu",
          layout_columns(
            col_widths = c(12),
            card(card_header("Données traitées"), DTOutput("raw_data_table")),
            card(
              card_header("Téléchargements intelligents"),
              layout_columns(
                col_widths = c(6, 6),
                downloadButton("download_filtered_csv", "Télécharger filtré (CSV)", class = "btn-outline-secondary w-100"),
                downloadButton("download_selected_csv", "Télécharger sélection (CSV)", class = "btn-outline-secondary w-100")
              ),
              helpText("Filtré = lignes après recherche/filtre dans le tableau. Sélection = lignes cliquées (ou issues du lasso plot).")
            )
          )
        ),
        nav_panel(
          "Avant vs Après",
          layout_columns(
            col_widths = c(6, 6),
            card(card_header("Résumé Avant/Après"), tableOutput("before_after_summary")),
            card(card_header("Colonnes impactées"), tableOutput("columns_diff_table"))
          ),
          layout_columns(
            col_widths = c(6, 6),
            card(card_header("Heatmap NA (Avant)"), plotOutput("missmap_raw", height = "340px")),
            card(card_header("Heatmap NA (Après)"), plotOutput("missmap_treated", height = "340px"))
          )
        ),
        nav_panel(
          "Journal",
          card(card_header("Journal des opérations"), DTOutput("log_table")),
          card(card_header("Versions sauvegardées"), DTOutput("versions_table"))
        )
      ),
      
      # ---- ICI : NA Map (simple) supprimée, il ne reste que Info ----
      layout_columns(
        col_widths = 12,
        card(card_header("Info"), verbatimTextOutput("dataset_info"))
      )
    )
  ),
  
  # ------------------ 2. Analyse Exploratoire ------------------
  nav_panel(
    title = "2. Analyse Exploratoire",
    layout_sidebar(
      sidebar = sidebar(
        title = "Paramètres",
        selectInput("var_x", "Axe X", choices = NULL),
        selectInput("var_y", "Axe Y (Optionnel)", choices = c("Aucun" = "none")),
        selectInput("color_var", "Groupe (Couleur)", choices = c("Aucune" = "none")),
        hr(),
        h6("Corrélation"),
        uiOutput("corr_vars_ui"),
        hr(),
        h6("Exploration paire (corr cliquable)"),
        selectInput("pair_x", "X", choices = NULL),
        selectInput("pair_y", "Y", choices = NULL),
        helpText("Sélectionne X/Y pour un scatter + corr/p-value (si numériques).")
      ),
      navset_card_tab(
        nav_panel("Graphique Interactif", plotlyOutput("main_plot", height = "600px")),
        nav_panel("Matrice Corrélation", plotOutput("corr_matrix", height = "620px")),
        nav_panel("Exploration paire", plotlyOutput("pair_plot", height = "600px"), verbatimTextOutput("pair_stats")),
        nav_panel(
          "Statistiques Détaillées",
          verbatimTextOutput("detailed_stats"),
          hr(),
          verbatimTextOutput("quality_report")
        ),
        nav_panel("Vue générale", plotlyOutput("all_boxplots", height = "650px")),
        nav_panel(
          "Box plots",
          sidebarLayout(
            sidebarPanel(
              width = 3,
              checkboxInput("box_use_sample", "Échantillonner (perf)", TRUE),
              conditionalPanel(
                "input.box_use_sample",
                sliderInput("box_sample_n", "Taille échantillon", min = 500, max = 20000, value = 5000, step = 500)
              ),
              checkboxInput("box_show_outliers", "Afficher outliers", FALSE),
              hr(),
              helpText("Affiche les boxplots de toutes les variables numériques.")
            ),
            mainPanel(plotlyOutput("boxplot_all", height = "650px"))
          )
        ),
        nav_panel(
          "Tableau de contingence",
          fluidRow(
            column(6, selectInput("ct_var1", "Variable 1", choices = NULL)),
            column(6, selectInput("ct_var2", "Variable 2", choices = NULL))
          ),
          checkboxInput("ct_prop", "Afficher en proportions", FALSE),
          tableOutput("ct_table")
        )
      )
    )
  ),
  
  # ------------------ 3. Data Quality ------------------
  nav_panel(
    title = "3. Data Quality",
    layout_sidebar(
      sidebar = sidebar(
        title = "Règles & exports",
        sliderInput("rule_na_pct", "Seuil NA (%)", min = 0, max = 100, value = 30, step = 1),
        numericInput("rule_nunique_min", "Cardinalité min (<=)", value = 1, min = 0, step = 1),
        numericInput("rule_sd_min", "SD min (near-zero var)", value = 1e-8, min = 0, step = 1e-8),
        sliderInput("rule_outlier_pct", "Seuil outliers (%)", min = 0, max = 100, value = 10, step = 1),
        hr(),
        downloadButton("download_profile_csv", "Exporter profilage (CSV)", class = "btn-outline-secondary w-100"),
        downloadButton("download_issues_csv", "Exporter issues (CSV)", class = "btn-outline-secondary w-100")
      ),
      navset_card_tab(
        nav_panel(
          "Score & résumé",
          layout_columns(
            col_widths = c(4, 8),
            value_box("Score Qualité", textOutput("quality_score_txt"), theme = "primary"),
            card(card_header("Résumé"), tableOutput("quality_summary"))
          )
        ),
        nav_panel("Profilage", card(card_header("Profilage colonnes"), DTOutput("profile_table"))),
        nav_panel("Issues", card(card_header("Issues détectées"), DTOutput("issues_table")))
      )
    )
  ),
  
  # ------------------ 4. Créateurs ------------------
  nav_panel(
    title = "4. Créateurs",
    div(
      style = "padding: 40px; max-width: 1200px; margin: 0 auto; background: white; min-height: 100vh;",
      div(
        style = "background: white; border-radius: 15px; padding: 40px; box-shadow: 0 10px 40px rgba(0,0,0,0.08);",
        h2("Notre équipe",
           style = "color: #2c3e50; border-bottom: 3px solid #e0e0e0; padding-bottom: 10px; margin-bottom: 22px;"),
        layout_columns(
          col_widths = c(4, 4, 4),
          card(
            style = "border: 0; background: #7B1E2B; color: white; box-shadow: 0 10px 30px rgba(0,0,0,0.10);",
            card_body(
              div(
                style = "text-align: center;",
                h4("Thomas Belaid", style = "margin-bottom: 16px; font-weight: 700; color: white;"),
                tags$a(
                  href = "https://www.linkedin.com/in/thomas-belaid-6a4095250/",
                  target = "_blank",
                  class = "btn btn-outline-light",
                  style = "width: 85%; font-weight: 700; font-size: 13px;",
                  "LinkedIn"
                )
              )
            )
          ),
          card(
            style = "border: 0; background: #7B1E2B; color: white; box-shadow: 0 10px 30px rgba(0,0,0,0.10);",
            card_body(
              div(
                style = "text-align: center;",
                h4("Daniel Da Silva", style = "margin-bottom: 16px; font-weight: 700; color: white;"),
                tags$a(
                  href = "https://www.linkedin.com/in/daniel-da-silva-50368a268/",
                  target = "_blank",
                  class = "btn btn-outline-light",
                  style = "width: 85%; font-weight: 700; font-size: 13px;",
                  "LinkedIn"
                )
              )
            )
          ),
          card(
            style = "border: 0; background: #7B1E2B; color: white; box-shadow: 0 10px 30px rgba(0,0,0,0.10);",
            card_body(
              div(
                style = "text-align: center;",
                h4("Mehdi Boussedra", style = "margin-bottom: 16px; font-weight: 700; color: white;"),
                tags$a(
                  href = "https://www.linkedin.com/in/mehdi-boussedra/",
                  target = "_blank",
                  class = "btn btn-outline-light",
                  style = "width: 85%; font-weight: 700; font-size: 13px;",
                  "LinkedIn"
                )
              )
            )
          )
        ),
        br(), br(),
        h1("À propos du projet",
           style = "text-align: center; color: #2c3e50; margin-bottom: 30px; font-weight: 700;"),
        layout_columns(
          col_widths = c(4, 4, 4),
          value_box(title = "Date de rendu", value = "21 décembre", theme = "primary"),
          value_box(
            title = "Outils utilisés",
            value = tagList(tags$div("R / RStudio"), tags$div("Shiny + bslib"), tags$div("Git (optionnel)")),
            theme = "primary"
          ),
          value_box(
            title = "Livrables",
            value = tagList(tags$div("App web Shiny"), tags$div("Pipeline ETL"), tags$div("EDA interactive")),
            theme = "primary"
          )
        ),
        br(), br(),
        card(
          style = "border: 0; box-shadow: 0 10px 30px rgba(0,0,0,0.06);",
          card_header(style = "background: #2c3e50; color: white; font-weight: 700;", "Librairies R utilisées"),
          card_body(
            tags$div(
              style = "display: flex; flex-wrap: wrap; gap: 10px;",
              lapply(
                c("shiny", "bslib", "dplyr", "DT", "ggplot2", "plotly",
                  "corrplot", "readxl", "readr", "tidyr", "caret", "writexl"),
                function(pkg) {
                  tags$span(
                    pkg,
                    class = "badge rounded-pill text-bg-light",
                    style = "font-size: 13px; padding: 10px 12px; border: 1px solid #e9ecef;"
                  )
                }
              )
            )
          )
        )
      )
    )
  )
)

# --- SERVER ---

server <- function(input, output, session) {
  
  raw_df <- reactiveVal(NULL)
  treated_df <- reactiveVal(NULL)
  file_sheets <- reactiveVal(NULL)
  
  rv <- reactiveValues(
    logs = data.frame(
      time = character(), action = character(), params = character(),
      rows = integer(), cols = integer(), na_total = integer(),
      stringsAsFactors = FALSE
    ),
    history = list(),
    versions = list(),
    version_meta = data.frame(
      name = character(), time = character(), rows = integer(), cols = integer(), na_total = integer(),
      stringsAsFactors = FALSE
    ),
    lasso_rows = integer()
  )
  
  add_log <- function(action, params, df) {
    rv$logs <- rbind(
      rv$logs,
      data.frame(
        time = format(Sys.time(), "%Y-%m-%d %H:%M:%S"),
        action = action,
        params = params,
        rows = nrow(df),
        cols = ncol(df),
        na_total = sum(is.na(df)),
        stringsAsFactors = FALSE
      )
    )
  }
  
  push_history <- function(df) {
    rv$history <- c(list(df), rv$history)
    if (length(rv$history) > 15) rv$history <- rv$history[1:15]
  }
  
  # ---- Navigation depuis Accueil (NOUVEAU) ----
  observeEvent(input$go_etl,       updateNavbarPage(session, inputId = "navbar", selected = "1. Data Engineering"))
  observeEvent(input$go_etl_2,     updateNavbarPage(session, inputId = "navbar", selected = "1. Data Engineering"))
  observeEvent(input$go_eda,       updateNavbarPage(session, inputId = "navbar", selected = "2. Analyse Exploratoire"))
  observeEvent(input$go_eda_2,     updateNavbarPage(session, inputId = "navbar", selected = "2. Analyse Exploratoire"))
  observeEvent(input$go_quality,   updateNavbarPage(session, inputId = "navbar", selected = "3. Data Quality"))
  observeEvent(input$go_quality_2, updateNavbarPage(session, inputId = "navbar", selected = "3. Data Quality"))
  
  observeEvent(input$file, {
    req(input$file)
    ext <- tools::file_ext(input$file$name)
    if (ext %in% c("xlsx", "xls")) file_sheets(excel_sheets(input$file$datapath)) else file_sheets(NULL)
  })
  
  output$sheet_selector <- renderUI({
    if (!is.null(file_sheets())) selectInput("excel_sheet", "Feuille Excel :", choices = file_sheets())
  })
  
  observeEvent(input$load, {
    req(input$file)
    ext <- tools::file_ext(input$file$name)
    tryCatch({
      df <- if (ext %in% c("xlsx", "xls")) {
        read_excel(input$file$datapath, sheet = input$excel_sheet %||% 1)
      } else {
        read_delim(input$file$datapath, delim = input$csv_sep, locale = locale(encoding = "UTF-8"), show_col_types = FALSE)
      }
      df <- as.data.frame(df)
      names(df) <- make.names(names(df), unique = TRUE)
      
      raw_df(df)
      treated_df(df)
      
      rv$logs <- rv$logs[0, ]
      rv$history <- list()
      rv$versions <- list()
      rv$version_meta <- rv$version_meta[0, ]
      rv$lasso_rows <- integer()
      
      add_log("LOAD", paste0("file=", input$file$name, ", ext=", ext), df)
      showNotification(paste("Chargé :", nrow(df), "lignes."), type = "message")
    }, error = function(e) {
      showNotification(paste("Erreur :", e$message), type = "error")
    })
  })
  
  observe({
    req(treated_df())
    cols <- names(treated_df())
    updateSelectInput(session, "col_convert", choices = cols)
    updateSelectInput(session, "var_x", choices = cols)
    updateSelectInput(session, "var_y", choices = c("Aucun" = "none", cols))
    updateSelectInput(session, "color_var", choices = c("Aucune" = "none", cols))
    updateSelectInput(session, "ct_var1", choices = cols)
    updateSelectInput(session, "ct_var2", choices = cols)
    updateSelectInput(session, "pair_x", choices = cols, selected = cols[1] %||% NULL)
    updateSelectInput(session, "pair_y", choices = cols, selected = cols[2] %||% NULL)
  })
  
  output$cols_to_remove_ui <- renderUI({
    req(treated_df())
    checkboxGroupInput("cols_to_remove", "Supprimer colonnes :", choices = names(treated_df()))
  })
  
  output$corr_vars_ui <- renderUI({
    req(treated_df())
    nums <- names(treated_df())[sapply(treated_df(), is.numeric)]
    if (length(nums) < 2) return(p("Pas assez de numériques."))
    checkboxGroupInput("corr_vars", "", choices = nums, selected = head(nums, 8))
  })
  
  observeEvent(input$apply_conversion, {
    req(treated_df(), input$col_convert)
    df <- treated_df()
    push_history(df)
    
    col <- input$col_convert
    type <- input$type_convert
    tryCatch({
      if (type == "num") {
        if (is.factor(df[[col]])) df[[col]] <- as.numeric(as.character(df[[col]])) else df[[col]] <- as.numeric(df[[col]])
      } else if (type == "fact") {
        df[[col]] <- as.factor(df[[col]])
      } else if (type == "char") {
        df[[col]] <- as.character(df[[col]])
      }
      treated_df(df)
      add_log("CONVERT", paste0(col, " -> ", type), df)
    }, warning = function(w) showNotification("Conversion avec pertes.", type = "warning"))
  })
  
  observeEvent(input$apply_all, {
    req(treated_df())
    df <- treated_df()
    push_history(df)
    
    if (isTRUE(input$do_dedup)) df <- distinct(df)
    if (isTRUE(input$do_trim)) df <- df %>% mutate(across(where(is.character), trimws))
    if (!is.null(input$cols_to_remove)) df <- df %>% dplyr::select(-dplyr::any_of(input$cols_to_remove))
    
    if (isTRUE(input$do_drop_all_na)) df <- df[, colSums(!is.na(df)) > 0, drop = FALSE]
    if (isTRUE(input$do_drop_constant)) df <- df[, sapply(df, function(x) dplyr::n_distinct(x, na.rm = TRUE) > 1), drop = FALSE]
    
    if (isTRUE(input$do_replace_val) && nzchar(input$val_to_replace)) {
      df <- df %>% mutate(across(where(is.character), ~na_if(., input$val_to_replace)))
      df <- df %>% mutate(across(where(is.factor), ~na_if(as.character(.), input$val_to_replace)))
    }
    
    if (input$na_treatment == "remove_all") {
      df <- na.omit(df)
    } else if (input$na_treatment == "simple_impute") {
      df <- df %>% mutate(across(where(is.numeric), ~ifelse(is.na(.), median(., na.rm=TRUE), .)))
      df <- df %>% mutate(across(where(is.character), ~ifelse(is.na(.), get_mode(.), .)))
      df <- df %>% mutate(across(where(is.factor), ~ifelse(is.na(.), get_mode(.), .)))
    } else if (input$na_treatment == "kmeans") {
      df <- impute_kmeans(df, input$n_clusters)
    }
    
    if (isTRUE(input$do_winsorize)) df <- df %>% mutate(across(where(is.numeric), ~winsorize(., input$win_prob)))
    
    if (isTRUE(input$do_log)) {
      df <- df %>% mutate(across(where(~is.numeric(.) && min(., na.rm=TRUE) >= 0), log1p))
    }
    
    if (isTRUE(input$do_cor_remove)) {
      nums <- df[, sapply(df, is.numeric), drop=FALSE]
      if (ncol(nums) > 1) {
        descrCor <- cor(na.omit(nums))
        highCorr <- findCorrelation(descrCor, cutoff = 0.9)
        if (length(highCorr) > 0) {
          cols_rem <- names(nums)[highCorr]
          df <- df[, !names(df) %in% cols_rem]
          showNotification(paste("Supprimé:", paste(cols_rem, collapse=", ")), type="warning")
        }
      }
    }
    
    if (isTRUE(input$do_scale)) {
      df <- df %>% mutate(across(where(~is.numeric(.) && var(., na.rm=TRUE) > 0), scale))
      df <- df %>% mutate(across(where(is.matrix), as.numeric))
    }
    
    treated_df(df)
    add_log("PIPELINE", "apply_all", df)
    showNotification("Pipeline exécuté avec succès.", type = "message")
  })
  
  observeEvent(input$undo, {
    req(treated_df())
    if (length(rv$history) == 0) {
      showNotification("Rien à annuler.", type = "warning")
      return()
    }
    prev <- rv$history[[1]]
    rv$history <- rv$history[-1]
    treated_df(prev)
    add_log("UNDO", "restore previous snapshot", prev)
    showNotification("Undo effectué.", type = "message")
  })
  
  observeEvent(input$reset_raw, {
    req(raw_df())
    push_history(treated_df())
    treated_df(raw_df())
    add_log("RESET_RAW", "treated_df <- raw_df", raw_df())
    showNotification("Retour à RAW.", type = "message")
  })
  
  observeEvent(input$save_version, {
    req(treated_df())
    nm <- paste0("v", nrow(rv$version_meta) + 1)
    df <- treated_df()
    rv$versions[[nm]] <- df
    rv$version_meta <- rbind(
      rv$version_meta,
      data.frame(
        name = nm,
        time = format(Sys.time(), "%Y-%m-%d %H:%M:%S"),
        rows = nrow(df),
        cols = ncol(df),
        na_total = sum(is.na(df)),
        stringsAsFactors = FALSE
      )
    )
    updateSelectInput(session, "compare_version",
                      choices = c("Aucune" = "none", rv$version_meta$name),
                      selected = "none")
    add_log("SAVE_VERSION", nm, df)
    showNotification(paste("Version sauvegardée :", nm), type = "message")
  })
  
  compare_df <- reactive({
    req(treated_df())
    if (is.null(input$compare_version) || input$compare_version == "none") return(NULL)
    v <- rv$versions[[input$compare_version]]
    if (is.null(v)) return(NULL)
    list(current = treated_df(), ref = v, ref_name = input$compare_version)
  })
  
  output$download_treated_csv <- downloadHandler(
    filename = function() paste0("base_traitee_", Sys.Date(), ".csv"),
    content = function(file) {
      req(treated_df())
      write.csv(treated_df(), file, row.names = FALSE, fileEncoding = "UTF-8")
    }
  )
  
  output$download_treated_xlsx <- downloadHandler(
    filename = function() paste0("base_traitee_", Sys.Date(), ".xlsx"),
    content = function(file) {
      req(treated_df())
      writexl::write_xlsx(treated_df(), path = file)
    }
  )
  
  output$raw_data_table <- renderDT({
    req(treated_df())
    datatable(
      treated_df(),
      options = list(scrollX = TRUE, pageLength = 8, dom = "tip"),
      rownames = FALSE,
      selection = "multiple"
    )
  })
  
  dt_proxy <- DT::dataTableProxy("raw_data_table")
  
  filtered_row_ids <- reactive({
    req(treated_df())
    ids <- input$raw_data_table_rows_all
    if (is.null(ids)) return(seq_len(nrow(treated_df())))
    ids
  })
  
  selected_row_ids <- reactive({
    req(treated_df())
    ids <- input$raw_data_table_rows_selected
    if (is.null(ids)) integer()
    ids
  })
  
  output$download_filtered_csv <- downloadHandler(
    filename = function() paste0("base_filtree_", Sys.Date(), ".csv"),
    content = function(file) {
      req(treated_df())
      ids <- filtered_row_ids()
      write.csv(treated_df()[ids, , drop = FALSE], file, row.names = FALSE, fileEncoding = "UTF-8")
    }
  )
  
  output$download_selected_csv <- downloadHandler(
    filename = function() paste0("base_selection_", Sys.Date(), ".csv"),
    content = function(file) {
      req(treated_df())
      ids <- selected_row_ids()
      df <- treated_df()
      if (length(ids) == 0) {
        write.csv(df[0, , drop = FALSE], file, row.names = FALSE, fileEncoding = "UTF-8")
      } else {
        write.csv(df[ids, , drop = FALSE], file, row.names = FALSE, fileEncoding = "UTF-8")
      }
    }
  )
  
  output$dataset_info <- renderText({
    req(treated_df())
    df <- treated_df()
    txt <- paste0("Lignes : ", nrow(df),
                  "\nColonnes : ", ncol(df),
                  "\nTotal NA : ", sum(is.na(df)))
    cmp <- compare_df()
    if (!is.null(cmp)) {
      txt <- paste0(
        txt,
        "\n\nComparaison vs ", cmp$ref_name, " :",
        "\nΔ lignes : ", nrow(cmp$current) - nrow(cmp$ref),
        "\nΔ colonnes : ", ncol(cmp$current) - ncol(cmp$ref),
        "\nΔ NA : ", sum(is.na(cmp$current)) - sum(is.na(cmp$ref))
      )
    }
    txt
  })
  
  # ---- SUPPRIMÉ : output$plot_na_treated ----
  
  output$before_after_summary <- renderTable({
    req(raw_df(), treated_df())
    before <- raw_df()
    after <- treated_df()
    data.frame(
      Metric = c("Lignes", "Colonnes", "Total NA"),
      Avant = c(nrow(before), ncol(before), sum(is.na(before))),
      Apres = c(nrow(after), ncol(after), sum(is.na(after)))
    )
  }, rownames = FALSE)
  
  output$columns_diff_table <- renderTable({
    req(raw_df(), treated_df())
    before <- raw_df()
    after <- treated_df()
    removed <- setdiff(names(before), names(after))
    added <- setdiff(names(after), names(before))
    common <- intersect(names(before), names(after))
    data.frame(
      Category = c("Colonnes supprimées", "Colonnes ajoutées", "Colonnes communes"),
      Count = c(length(removed), length(added), length(common)),
      Example = c(
        if (length(removed) > 0) paste(head(removed, 8), collapse = ", ") else "-",
        if (length(added) > 0) paste(head(added, 8), collapse = ", ") else "-",
        if (length(common) > 0) paste(head(common, 8), collapse = ", ") else "-"
      )
    )
  }, rownames = FALSE)
  
  make_missing_heatmap <- function(df, title) {
    if (is.null(df) || nrow(df) == 0 || ncol(df) == 0) return(NULL)
    max_rows <- 250
    if (nrow(df) > max_rows) {
      set.seed(123)
      df <- df[sample(seq_len(nrow(df)), max_rows), , drop = FALSE]
    }
    mm <- as.data.frame(lapply(df, function(x) is.na(x)))
    mm$row_id <- seq_len(nrow(mm))
    long <- tidyr::pivot_longer(mm, cols = -row_id, names_to = "variable", values_to = "is_na")
    
    ggplot(long, aes(x = variable, y = row_id, fill = is_na)) +
      geom_tile() +
      scale_fill_manual(values = c(`TRUE` = "#e74c3c", `FALSE` = "#ecf0f1"), name = "NA") +
      theme_minimal() +
      theme(
        axis.text.x = element_text(angle = 45, hjust = 1, size = 9),
        axis.text.y = element_blank(),
        axis.title = element_blank(),
        panel.grid = element_blank(),
        legend.position = "top"
      ) +
      ggtitle(title)
  }
  
  output$missmap_raw <- renderPlot({
    req(raw_df())
    make_missing_heatmap(raw_df(), "Valeurs manquantes (Avant)")
  }, width = 900, height = 340)
  
  output$missmap_treated <- renderPlot({
    req(treated_df())
    make_missing_heatmap(treated_df(), "Valeurs manquantes (Après)")
  }, width = 900, height = 340)
  
  output$log_table <- renderDT({
    datatable(rv$logs, options = list(pageLength = 10, scrollX = TRUE), rownames = FALSE)
  })
  
  output$versions_table <- renderDT({
    datatable(rv$version_meta, options = list(pageLength = 10, scrollX = TRUE), rownames = FALSE)
  })
  
  output$download_replay_script <- downloadHandler(
    filename = function() paste0("replay_pipeline_", Sys.Date(), ".R"),
    content = function(file) {
      lines <- c(
        "## replay_pipeline.R",
        "## Script généré par l'app Shiny (rejoue la configuration courante du pipeline)",
        "",
        "library(dplyr)",
        "library(tidyr)",
        "library(caret)",
        "",
        "get_mode <- function(v) {",
        "  uniqv <- unique(na.omit(v))",
        "  if (length(uniqv) == 0) return(NA)",
        "  uniqv[which.max(tabulate(match(v, uniqv)))]",
        "}",
        "",
        "winsorize <- function(x, prob = 0.05) {",
        "  if (!is.numeric(x)) return(x)",
        "  q <- quantile(x, probs = c(prob, 1 - prob), na.rm = TRUE)",
        "  x[x < q[1]] <- q[1]",
        "  x[x > q[2]] <- q[2]",
        "  x",
        "}",
        "",
        "run_pipeline <- function(df) {"
      )
      
      lines <- c(lines, sprintf("  do_dedup <- %s", ifelse(isTRUE(input$do_dedup), "TRUE", "FALSE")))
      lines <- c(lines, sprintf("  do_trim <- %s", ifelse(isTRUE(input$do_trim), "TRUE", "FALSE")))
      cols_rm <- input$cols_to_remove
      cols_rm <- if (is.null(cols_rm)) character() else cols_rm
      lines <- c(lines, sprintf("  cols_to_remove <- c(%s)", paste(sprintf("'%s'", cols_rm), collapse = ", ")))
      lines <- c(lines, sprintf("  do_drop_all_na <- %s", ifelse(isTRUE(input$do_drop_all_na), "TRUE", "FALSE")))
      lines <- c(lines, sprintf("  do_drop_constant <- %s", ifelse(isTRUE(input$do_drop_constant), "TRUE", "FALSE")))
      lines <- c(lines, sprintf("  do_replace_val <- %s", ifelse(isTRUE(input$do_replace_val), "TRUE", "FALSE")))
      lines <- c(lines, sprintf("  val_to_replace <- '%s'", ifelse(is.null(input$val_to_replace), "", input$val_to_replace)))
      lines <- c(lines, sprintf("  na_treatment <- '%s'", input$na_treatment))
      lines <- c(lines, sprintf("  n_clusters <- %s", input$n_clusters))
      lines <- c(lines, sprintf("  do_winsorize <- %s", ifelse(isTRUE(input$do_winsorize), "TRUE", "FALSE")))
      lines <- c(lines, sprintf("  win_prob <- %s", input$win_prob))
      lines <- c(lines, sprintf("  do_log <- %s", ifelse(isTRUE(input$do_log), "TRUE", "FALSE")))
      lines <- c(lines, sprintf("  do_scale <- %s", ifelse(isTRUE(input$do_scale), "TRUE", "FALSE")))
      lines <- c(lines, sprintf("  do_cor_remove <- %s", ifelse(isTRUE(input$do_cor_remove), "TRUE", "FALSE")))
      
      lines <- c(lines,
                 "",
                 "  if (do_dedup) df <- distinct(df)",
                 "  if (do_trim) df <- df %>% mutate(across(where(is.character), trimws))",
                 "  if (length(cols_to_remove) > 0) df <- df %>% dplyr::select(-dplyr::any_of(cols_to_remove))",
                 "  if (do_drop_all_na) df <- df[, colSums(!is.na(df)) > 0, drop = FALSE]",
                 "  if (do_drop_constant) df <- df[, sapply(df, function(x) dplyr::n_distinct(x, na.rm = TRUE) > 1), drop = FALSE]",
                 "  if (do_replace_val && nzchar(val_to_replace)) {",
                 "    df <- df %>% mutate(across(where(is.character), ~na_if(., val_to_replace)))",
                 "    df <- df %>% mutate(across(where(is.factor), ~na_if(as.character(.), val_to_replace)))",
                 "  }",
                 "  if (na_treatment == 'remove_all') {",
                 "    df <- na.omit(df)",
                 "  } else if (na_treatment == 'simple_impute') {",
                 "    df <- df %>% mutate(across(where(is.numeric), ~ifelse(is.na(.), median(., na.rm=TRUE), .)))",
                 "    df <- df %>% mutate(across(where(is.character), ~ifelse(is.na(.), get_mode(.), .)))",
                 "    df <- df %>% mutate(across(where(is.factor), ~ifelse(is.na(.), get_mode(.), .)))",
                 "  }",
                 "  if (do_winsorize) df <- df %>% mutate(across(where(is.numeric), ~winsorize(., win_prob)))",
                 "  if (do_log) df <- df %>% mutate(across(where(~is.numeric(.) && min(., na.rm=TRUE) >= 0), log1p))",
                 "  if (do_cor_remove) {",
                 "    nums <- df[, sapply(df, is.numeric), drop=FALSE]",
                 "    if (ncol(nums) > 1) {",
                 "      descrCor <- cor(na.omit(nums))",
                 "      highCorr <- findCorrelation(descrCor, cutoff = 0.9)",
                 "      if (length(highCorr) > 0) {",
                 "        cols_rem <- names(nums)[highCorr]",
                 "        df <- df[, !names(df) %in% cols_rem]",
                 "      }",
                 "    }",
                 "  }",
                 "  if (do_scale) {",
                 "    df <- df %>% mutate(across(where(~is.numeric(.) && var(., na.rm=TRUE) > 0), scale))",
                 "    df <- df %>% mutate(across(where(is.matrix), as.numeric))",
                 "  }",
                 "  df",
                 "}",
                 "",
                 "# df2 <- run_pipeline(df)"
      )
      
      writeLines(lines, con = file, useBytes = TRUE)
    }
  )
  
  output$main_plot <- renderPlotly({
    req(treated_df(), input$var_x)
    df <- treated_df()
    p <- ggplot(df, aes_string(x = input$var_x)) + theme_minimal()
    
    if (input$var_y == "none") {
      if (is.numeric(df[[input$var_x]])) p <- p + geom_histogram(fill = "#34495e", alpha=0.8, bins = 30)
      else p <- p + geom_bar(fill = "#34495e", alpha=0.8)
    } else {
      p <- p + aes_string(y = input$var_y)
      if (input$color_var != "none") p <- p + aes_string(color = input$color_var)
      if (is.numeric(df[[input$var_x]]) && is.numeric(df[[input$var_y]])) {
        p <- p + geom_point(alpha=0.6) + geom_smooth(method="lm", se=FALSE)
      } else {
        p <- p + geom_boxplot()
      }
    }
    
    ggplotly(p, source = "main") %>% layout(dragmode = "lasso")
  })
  
  observeEvent(plotly::event_data("plotly_selected", source = "main"), {
    req(treated_df())
    ed <- plotly::event_data("plotly_selected", source = "main")
    if (is.null(ed) || nrow(ed) == 0) return()
    if (!is.null(ed$pointNumber)) {
      idx <- unique(ed$pointNumber + 1)
      idx <- idx[idx >= 1 & idx <= nrow(treated_df())]
      rv$lasso_rows <- idx
    }
  })
  
  output$pair_plot <- renderPlotly({
    req(treated_df(), input$pair_x, input$pair_y)
    df <- treated_df()
    x <- input$pair_x
    y <- input$pair_y
    validate(need(x != y, "Choisis deux colonnes différentes."))
    
    p <- ggplot(df, aes_string(x = x, y = y)) +
      geom_point(alpha = 0.6, color = "#34495e") +
      theme_minimal()
    
    if (is.numeric(df[[x]]) && is.numeric(df[[y]])) {
      p <- p + geom_smooth(method = "lm", se = FALSE, color = "#7B1E2B")
    } else {
      p <- p + geom_boxplot(aes_string(group = x), alpha = 0.4)
    }
    
    ggplotly(p, source = "pair") %>% layout(dragmode = "lasso")
  })
  
  output$pair_stats <- renderPrint({
    req(treated_df(), input$pair_x, input$pair_y)
    df <- treated_df()
    x <- input$pair_x
    y <- input$pair_y
    if (!is.numeric(df[[x]]) || !is.numeric(df[[y]])) {
      cat("Stats: corr/p-value disponibles uniquement si X et Y sont numériques.\n")
      return(invisible(NULL))
    }
    ok <- complete.cases(df[[x]], df[[y]])
    if (sum(ok) < 3) {
      cat("Pas assez de données complètes pour corrélation.\n")
      return(invisible(NULL))
    }
    ct <- suppressWarnings(cor.test(df[[x]][ok], df[[y]][ok]))
    cat("Corrélation (Pearson):", round(ct$estimate, 4), "\n")
    cat("p-value:", format.pval(ct$p.value, digits = 3), "\n")
    cat("n:", sum(ok), "\n")
  })
  
  output$corr_matrix <- renderPlot({
    req(treated_df(), input$corr_vars)
    if (length(input$corr_vars) < 2) return(NULL)
    M <- cor(na.omit(treated_df()[, input$corr_vars]))
    corrplot(
      M,
      method = "color",
      type = "lower",
      addCoef.col = "black",
      tl.col = "black",
      cl.col = "black",
      diag = FALSE
    )
  }, width = 900, height = 620)
  
  output$detailed_stats <- renderPrint({
    req(treated_df())
    df <- treated_df()
    nums <- df[, sapply(df, is.numeric), drop=FALSE]
    if (ncol(nums) > 0) summary(nums) else "Pas de variables numériques."
  })
  
  output$quality_report <- renderPrint({
    req(treated_df())
    df <- treated_df()
    na_pct <- round(colMeans(is.na(df)) * 100, 2)
    nunique <- sapply(df, function(x) dplyr::n_distinct(x, na.rm = TRUE))
    rep <- data.frame(
      column = names(df),
      na_pct = na_pct,
      nunique = nunique,
      type = sapply(df, function(x) paste(class(x), collapse = ","))
    )
    rep <- rep[order(-rep$na_pct, rep$column), ]
    print(head(rep, 30))
  })
  
  output$all_boxplots <- renderPlotly({
    req(treated_df())
    df <- treated_df()
    num_cols <- names(df)[sapply(df, is.numeric)]
    validate(need(length(num_cols) > 0, "Pas de variables numériques."))
    
    long <- df %>%
      dplyr::select(dplyr::all_of(num_cols)) %>%
      tidyr::pivot_longer(cols = dplyr::everything(), names_to = "variable", values_to = "value")
    
    p <- ggplot(long, aes(x = variable, y = value)) +
      geom_boxplot(fill = "#34495e", alpha = 0.8, outlier.alpha = 0.4) +
      theme_minimal() +
      theme(axis.text.x = element_text(angle = 45, hjust = 1))
    
    ggplotly(p)
  })
  
  num_long_for_box <- reactive({
    req(treated_df())
    df <- treated_df()
    num_cols <- names(df)[sapply(df, is.numeric)]
    validate(need(length(num_cols) > 0, "Pas de variables numériques."))
    df_num <- df[, num_cols, drop = FALSE]
    
    if (isTRUE(input$box_use_sample)) {
      n <- min(nrow(df_num), input$box_sample_n)
      set.seed(123)
      df_num <- df_num[sample(seq_len(nrow(df_num)), n), , drop = FALSE]
    }
    
    tidyr::pivot_longer(df_num, cols = dplyr::everything(), names_to = "variable", values_to = "value")
  })
  
  output$boxplot_all <- renderPlotly({
    req(num_long_for_box())
    long <- num_long_for_box()
    p <- ggplot(long, aes(x = variable, y = value)) +
      geom_boxplot(
        fill = "#34495e",
        alpha = 0.8,
        outlier.shape = if (isTRUE(input$box_show_outliers)) 19 else NA,
        outlier.alpha = 0.4
      ) +
      theme_minimal() +
      theme(axis.text.x = element_text(angle = 45, hjust = 1))
    ggplotly(p)
  })
  
  output$ct_table <- renderTable({
    req(treated_df(), input$ct_var1, input$ct_var2)
    df <- treated_df()
    tab <- table(as.factor(df[[input$ct_var1]]), as.factor(df[[input$ct_var2]]), useNA = "ifany")
    if (isTRUE(input$ct_prop)) round(prop.table(tab), 4) else tab
  }, rownames = TRUE)
  
  # --- Data Quality ---
  rules_reactive <- reactive({
    list(
      na_pct_thresh = input$rule_na_pct,
      nunique_min = input$rule_nunique_min,
      sd_min = input$rule_sd_min,
      outlier_pct_thresh = input$rule_outlier_pct
    )
  })
  
  profile_reactive <- reactive({
    req(treated_df())
    profile_dataset(treated_df())
  })
  
  issues_reactive <- reactive({
    req(profile_reactive())
    compute_quality_issues(profile_reactive(), rules_reactive())
  })
  
  score_reactive <- reactive({
    req(profile_reactive())
    quality_score(profile_reactive(), rules_reactive())
  })
  
  output$quality_score_txt <- renderText({
    s <- score_reactive()
    if (is.na(s)) "-" else paste0(s, " / 100")
  })
  
  output$quality_summary <- renderTable({
    req(profile_reactive())
    prof <- profile_reactive()
    data.frame(
      Metric = c("Colonnes", "Colonnes num.", "Colonnes cat./texte", "NA moyen (%)", "NA max (%)"),
      Value = c(
        nrow(prof),
        sum(grepl("numeric", prof$type, ignore.case = TRUE)),
        sum(!grepl("numeric", prof$type, ignore.case = TRUE)),
        round(mean(prof$na_pct, na.rm = TRUE), 2),
        round(max(prof$na_pct, na.rm = TRUE), 2)
      )
    )
  }, rownames = FALSE)
  
  output$profile_table <- renderDT({
    req(profile_reactive())
    datatable(profile_reactive(), options = list(scrollX = TRUE, pageLength = 15), rownames = FALSE)
  })
  
  output$issues_table <- renderDT({
    iss <- issues_reactive()
    if (is.null(iss) || nrow(iss) == 0) {
      iss <- data.frame(
        column = character(), severity = character(), rule = character(), detail = character(),
        stringsAsFactors = FALSE
      )
    }
    datatable(iss, options = list(scrollX = TRUE, pageLength = 15), rownames = FALSE)
  })
  
  output$download_profile_csv <- downloadHandler(
    filename = function() paste0("profilage_", Sys.Date(), ".csv"),
    content = function(file) {
      req(profile_reactive())
      write.csv(profile_reactive(), file, row.names = FALSE, fileEncoding = "UTF-8")
    }
  )
  
  output$download_issues_csv <- downloadHandler(
    filename = function() paste0("issues_", Sys.Date(), ".csv"),
    content = function(file) {
      iss <- issues_reactive()
      if (is.null(iss)) iss <- data.frame()
      write.csv(iss, file, row.names = FALSE, fileEncoding = "UTF-8")
    }
  )
  
  # --- Lasso -> sélection visuelle dans DT via proxy ---
  observe({
    req(treated_df())
    ids_filtered <- input$raw_data_table_rows_all
    if (!is.null(ids_filtered) && length(ids_filtered) != nrow(treated_df())) return()
    
    idx <- rv$lasso_rows
    if (is.null(idx)) return()
    if (length(idx) == 0) {
      DT::selectRows(dt_proxy, NULL)
      return()
    }
    DT::selectRows(dt_proxy, idx)
  })
  
} # fin server()

shinyApp(ui, server)

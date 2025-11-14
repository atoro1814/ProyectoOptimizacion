import random
import numpy as np
import os

# --- Configuracion de los Tipos de Instancia ---

TIPOS_INSTANCIA = {
    "Pequenas": {
        "rango_dias": (5, 7),
        "rango_trab": (5, 15),
        "num_turnos": 2  # Ad-hoc para pequeñas: solo 2 turnos
    },
    "Medianas": {
        "rango_dias": (7, 14),
        "rango_trab": (15, 45),
        "num_turnos": 3  # 3 turnos para medianas
    },
    "Grandes": {
        "rango_dias": (14, 28),
        "rango_trab": (45, 90),
        "num_turnos": 3  # 3 turnos para grandes
    }
}

# Cantidad de instancias a generar por cada tamaño
NUM_POR_TIPO = 5

# --- Funciones Auxiliares para Formatear la Salida (Corregidas v3) ---

def format_dzn_array_2d(arr):
    """
    Convierte un array 2D (como DEMANDA) al formato [| ... |]
    """
    filas_str = []
    # 'arr' es 2D, ej: (7, 2). 'fila' es 1D, ej: (2,)
    for fila in arr:
        filas_str.append(", ".join(map(str, fila)))
    
    # Une las filas con '|'
    return "[| " + "\n\t| ".join(filas_str) + " |]"

def format_dzn_array_3d(arr):
    """
    Convierte un array 3D (como DISPOSICION) al formato [| ..., ..., ... |]
    """
    slices_str = []
    # 'arr' es 3D, ej: (10, 7, 2). 'slice_2d' es 2D, ej: (7, 2)
    for slice_2d in arr:
        # Reutilizamos la lógica de format_dzn_array_2d pero SIN los [|...|]
        filas_str = []
        # 'fila' es 1D, ej: (2,)
        for fila in slice_2d:
            filas_str.append(", ".join(map(str, fila)))
        
        # Formateamos UN slice 2D
        un_slice_formateado = "| " + "\n\t\t| ".join(filas_str) + " |"
        slices_str.append(un_slice_formateado)
    
    # Unimos todos los slices 2D con un ','
    return "[| " + ",\n\n".join(slices_str) + "\n|]"


# --- NUEVA FUNCION: Generador del Modelo (.mzn) ---
# Esta función escribe el archivo .mzn con el modelo completo.
# Responde a la corrección del profesor.

def crear_modelo_mzn(directorio_base):
    """
    Crea el archivo .mzn que contiene el modelo (F.O. y Restricciones).
    """
    
    # Todo el modelo de MiniZinc va dentro de este string.
    # NOTA: Los {} de MiniZinc se deben "escapar" como {{}} en Python.
    # El \(objective) se escapa como \\(objective).
    modelo_mzn_string = f"""
% --- MODELO DE OPTIMIZACIÓN DE TURNOS - GRUPO 13 ---
% Este archivo es generado automáticamente por 'Generador_Completo_Grupo13.py'

% --- 1. PARÁMETROS Y CONJUNTOS (Leídos desde .dzn) ---

int: N_TRABAJADORES; % Número de trabajadores
int: N_DIAS;         % Número de días (H)
int: N_TURNOS;       % Número de turnos (2 para pequeñas, 3 para medianas/grandes)

% Conjuntos (derivados)
set of int: TRABAJADORES = 1..N_TRABAJADORES;
set of int: DIAS = 1..N_DIAS;
set of int: TURNOS = 1..N_TURNOS;

% Parámetros (datos de la instancia)
array[DIAS, TURNOS] of int: DEMANDA;
array[TRABAJADORES, DIAS, TURNOS] of int: DISPOSICION;

% --- 2. LÓGICA DE FINES DE SEMANA (Derivada del enunciado) ---
% El enunciado dice que el horizonte "siempre comienza en lunes".
int: N_FINES_DE_SEMANA = floor(N_DIAS / 7);
set of int: FINES_DE_SEMANA = 1..N_FINES_DE_SEMANA;

function int: SABADO_DE_K(int: k) = (k-1)*7 + 6;
function int: DOMINGO_DE_K(int: k) = k*7;

% --- 3. VARIABLES DE DECISIÓN ---

array[TRABAJADORES, DIAS, TURNOS] of var 0..1: x;
array[TRABAJADORES, FINES_DE_SEMANA] of var 0..1: w;

% --- 4. FUNCIÓN OBJETIVO: Maximizar Disposición Total ---

solve maximize sum(i in TRABAJADORES, d in DIAS, t in TURNOS) (
    DISPOSICION[i,d,t] * x[i,d,t]
);

% --- 5. RESTRICCIONES ---

% R1: Cobertura de la Demanda
constraint forall(d in DIAS, t in TURNOS) (
    sum(i in TRABAJADORES) (x[i,d,t]) = DEMANDA[d,t]
);

% R2: Límite de Turnos por Día (máx 2)
constraint forall(i in TRABAJADORES, d in DIAS) (
    sum(t in TURNOS) (x[i,d,t]) <= 2
);

% R3: Descanso Noche-Mañana (Asume Noche=3, Mañana=1)
constraint forall(i in TRABAJADORES, d in 1..N_DIAS-1) (
    if N_TURNOS = 3 then
        x[i, d, 3] + x[i, d+1, 1] <= 1
    else
        true % No aplica para instancias de 2 turnos
    endif
);

% R4: Límite de Fines de Semana Trabajados
int: M = N_TURNOS * 2; % Constante grande

% R4.1: Enlace x -> w (Si trabaja, w=1)
constraint forall(i in TRABAJADORES, k in FINES_DE_SEMANA) (
    let {{ 
        int: d_s = SABADO_DE_K(k), 
        int: d_d = DOMINGO_DE_K(k) 
    }} in
    sum(t in TURNOS) (x[i, d_s, t] + x[i, d_d, t]) <= M * w[i,k]
);

% R4.2: Enlace x -> w (Si no trabaja, w=0)
constraint forall(i in TRABAJADORES, k in FINES_DE_SEMANA) (
    let {{ 
        int: d_s = SABADO_DE_K(k), 
        int: d_d = DOMINGO_DE_K(k) 
    }} in
    w[i,k] <= sum(t in TURNOS) (x[i, d_s, t] + x[i, d_d, t])
);

% R4.3: Restricción de Consecutividad (máx 2 de 3)
constraint if N_FINES_DE_SEMANA >= 3 then
    forall(i in TRABAJADORES, k in 1..(N_FINES_DE_SEMANA - 2)) (
        w[i,k] + w[i,k+1] + w[i,k+2] <= 2
    )
else
    true
endif;

% R5: RESTRICCIÓN DE COMPATIBILIDAD (Disposicion = 0)
constraint forall(i in TRABAJADORES, d in DIAS, t in TURNOS) (
    x[i,d,t] <= DISPOSICION[i,d,t]
);

% --- 6. SALIDA DE DATOS ---
output [
  "Objetivo = \\(objective);\\n",
  "Solucion_x = \\n", show3d(x), ";\\n"
];
"""

    # Escribir el string en un archivo .mzn
    nombre_archivo_mzn = os.path.join(directorio_base, "proyecto.mzn")
    try:
        with open(nombre_archivo_mzn, "w", encoding="utf-8") as f:
            f.write(modelo_mzn_string)
        print(f"Éxito: Modelo guardado en {nombre_archivo_mzn}")
    except IOError as e:
        print(f"Error escribiendo archivo {nombre_archivo_mzn}: {e}")


# --- Funcion Principal del Generador de Instancias (.dzn) ---

def crear_instancia_dzn(tamano, id_instancia, params, directorio_base):
    """
    Crea un archivo .dzn para una instancia especifica.
    """
    print(f"Generando instancia: {tamano} #{id_instancia}...")

    # 1. Definir parametros base segun el tamaño
    rango_dias = params["rango_dias"]
    rango_trab = params["rango_trab"]
    cantidad_turnos = params["num_turnos"]

    total_dias = random.randint(rango_dias[0], rango_dias[1])
    total_trabajadores = random.randint(rango_trab[0], rango_trab[1])

    # 2. Generar Demanda (Requerimiento de personal)
    media_dem = (total_trabajadores / cantidad_turnos) * 0.7
    desv_dem = 3.0
    demanda_float = np.random.normal(
        loc=media_dem, 
        scale=desv_dem, 
        size=(total_dias, cantidad_turnos)
    )
    requerimiento_personal = np.round(demanda_float).astype(int)
    requerimiento_personal[requerimiento_personal < 0] = 0 

    # 3. Generar Disposicion (Preferencias) de los trabajadores
    preferencias = np.random.randint(
        0, 11, 
        size=(total_trabajadores, total_dias, cantidad_turnos)
    )

    # 4. Crear el contenido del archivo .dzn
    texto_dzn = f"""
% --- Instancia {tamano} #{id_instancia} ---
% Este archivo es generado automáticamente por 'Generador_Completo_Grupo13.py'

% Conjuntos
N_TRABAJADORES = {total_trabajadores};
N_DIAS = {total_dias};
N_TURNOS = {cantidad_turnos};

% Parametros

% Demanda de personal [dia, turno]
DEMANDA = 
{format_dzn_array_2d(requerimiento_personal)};

% Disposicion de personal [trabajador, dia, turno]
DISPOSICION = 
{format_dzn_array_3d(preferencias)};
"""

    # 5. Escribir el archivo .dzn
    path_salida = os.path.join(directorio_base, "instancias", tamano)
    os.makedirs(path_salida, exist_ok=True)
    nombre_archivo = os.path.join(path_salida, f"instancia_{id_instancia}.dzn")
    
    try:
        with open(nombre_archivo, "w", encoding="utf-8") as f:
            f.write(texto_dzn)
    except IOError as e:
        print(f"Error escribiendo archivo {nombre_archivo}: {e}")

# --- Loop principal para generar todas las instancias ---

print("Iniciando generador completo...")

directorio_proyecto = os.path.dirname(os.path.abspath(__file__))

# --- (NUEVO) ---
# 1. Crear el archivo del MODELO (.mzn) una vez
crear_modelo_mzn(directorio_proyecto)
# --- (FIN NUEVO) ---

# 2. Iterar y crear todos los archivos de DATOS (.dzn)
print("\n--- Iniciando generación de instancias .dzn ---")
for tamano, parametros in TIPOS_INSTANCIA.items():
    for i in range(NUM_POR_TIPO):
        crear_instancia_dzn(tamano, i + 1, parametros, directorio_proyecto)
        
print("---------------------------------")
print(f"Generacion completada.")
print(f"Modelo guardado en: {os.path.join(directorio_proyecto, 'proyecto.mzn')}")
print(f"Instancias guardadas en: {os.path.join(directorio_proyecto, 'instancias')}")
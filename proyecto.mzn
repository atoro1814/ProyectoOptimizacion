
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
    let { 
        int: d_s = SABADO_DE_K(k), 
        int: d_d = DOMINGO_DE_K(k) 
    } in
    sum(t in TURNOS) (x[i, d_s, t] + x[i, d_d, t]) <= M * w[i,k]
);

% R4.2: Enlace x -> w (Si no trabaja, w=0)
constraint forall(i in TRABAJADORES, k in FINES_DE_SEMANA) (
    let { 
        int: d_s = SABADO_DE_K(k), 
        int: d_d = DOMINGO_DE_K(k) 
    } in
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
  "Objetivo = \(_objective);\n",
  "Solucion_x = \n", show3d(x), ";\n"
];

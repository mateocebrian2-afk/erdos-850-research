# Erdős 850 · etapa 31: cancelación exacta y suelo acoplado adaptado

Autor: Mateo Cebrián Fraile. Investigación matemática, exploración numérica y formalización asistidas por ChatGPT. **Avance parcial: ni u=15 ni el problema completo están resueltos.**

## Nuevo resultado incondicional

Para cualquier hipotética solución de la rama descendente `Baja23 p q a b c d t 15`, se pone

    n = floor(c/1152), K = 100 n, delta = c - 1152 n.
    n >= 339, 0 <= delta < 1152.

Con el perfil de siete bloques de la etapa 30 y cuatro columnas de alturas independientes, existe un menor real I no nulo, obtenido mediante la matriz de interpolación, y una asignación horizontal maximizadora τ. Sea Lmax la suma dotAny e L τ. Lean demuestra

    log |det I| + Lmax log q
        > (70.4395 K^2 + 1.245 K delta) log 2.

Teorema: `Cubic850.N31.preparedSharp15`. Esta cota es **para el determinante real con la potencia horizontal añadida**; 70.4395 no puede compararse directamente con 44.825, que era el suelo del entero totalmente normalizado.

El teorema `preparedVariable15` conserva los pesos logarítmicos exactos:
    K^2 (43.952 log 2 + 16.284 log 3 + 0.292 log 5)
    + 1.245 K delta log 2.

## 1. Cancelación exacta de la normalización

El entero D no nulo de las etapas anteriores cumple

    |D| = |det I| q^Lmax / 3^b,

donde b es el mínimo de la suma de exponentes verticales. La dualidad acoplada de etapa 30 no debe estimar b numéricamente: la nueva cota es

    v3(|D|) > C - b,    C >= 16.284 K^2.

Por tanto, el término -b log 3 se cancela exactamente al combinar la valoración con log|D|. No se hace ninguna hipótesis adicional sobre el tamaño de b ni se usa un transporte continuo para reemplazarlo. `cancelLog` y `coupledWindow15` formalizan esta cancelación para el mismo entero D.

## 2. Certificado racional para el acoplamiento

Los siete desplazamientos y los 21 coeficientes λ de la dualidad aritmética están especificados en `Datos31.lean` como racionales exactos. La envolvente negativa es el máximo de cero y siete rectas. Es convexa. Se aplica `variableTrap` con 128 intervalos por columna y alturas exteriores racionales 1.61018 y 1.89018. Así se cubre toda retícula seleccionada, incluidos los seis puntos extra por columna, sin exigir que el menor contenga todos los puntos.

El certificado de trapecios da una suma <= 14.6683. El paso al potencial inferior U da Σ U >= -13.0583 K². Los otros términos se mantienen exactamente o se acotan de manera racional:

    Σ S_k s_k = -34.072956 K²
    Σ λ² / (2(1 + geom(3,8))) <= 2.437137 K²
    Σ S_k² = 91658 n².

Se conservan los términos lineales de Legendre y factoriales. `coupledCoefficient` deduce C >= 16.284 K² para todo n >= 339, sin límites asintóticos.

## 3. Recuperar el resto de c en la valoración de 2

En la segunda capa de Newton, en lugar de sustituir c por 1152n, se usa el presupuesto (1465n-c)^2 / 5. La reducción del presupuesto respecto al de etapa 30 es

    ((313n)^2 - (313n-delta)^2)/5
      = (626 n delta - delta^2)/5
      >= 124.5 n delta = 1.245 K delta.

La última desigualdad usa delta < 1152 y n >= 339. `binaryWindowVariable7` formaliza la mejora desde las divisibilidades, y `coupledWindowVariable15` la reúne con 3 y 5 sobre el mismo D. Las comparaciones 2^1054 <= 3^665 y 2^1832 <= 5^789 mejoran también las razones logarítmicas certificadas.

## 4. Un solo certificado de momentos

`jointEnvelope`, `jointLogUpper` y `jointWindowCriterion` permiten combinar las envolventes superior (momentos y máximo horizontal) e inferior (residuos de 3) **antes** de sumar sobre los puntos seleccionados. Así se puede cobrar una sola vez el defecto de 24 puntos, sin un término de transporte vertical independiente.

`parameter15` reduce los parámetros analíticos a

    R=c/K, T=t/K, A=log(q)/(K log 2)
    11.52 <= R < 11.554, 0 < T < .471,
    1.5849624 T < A,
    15 A + (T+15/K)/2 * 1.5849624 <= R.

`quince_condicional31` demuestra False de una hipótesis Baja23 u=15 si se prueba el techo superior `Techo15Sharp`. La hipótesis del techo **sigue abierta**.

## 5. Exploración, NO demostración

El coste vertical ideal del perfil actual es exactamente 128937/8000 = 16.117125 en unidades K². Al sumar ese coste ideal a los techos optimizados en el límite continuo y compararlos con el nuevo suelo finito, se obtienen las siguientes brechas (techo menos suelo, unidades K² log 2):

| theta | R=11.52 | R=11.554 |
|---:|---:|---:|
| 0 | +0.001475 | +0.000372 |
| .125 | -0.023196 | -0.022632 |
| .25 | -0.048107 | -0.044511 |
| .5 | -0.098447 | -0.099340 |
| .75 | -0.147320 | -0.148807 |
| 1 | -0.194061 | -0.195774 |

Los extremos R=11.554 y theta=0,1 se usan como valores límite de exploración. Son muestras numéricas, no cotas intermedias ni estimaciones finitas de la matriz. En particular NO prueban una región excluida.

Se prueba adicionalmente un candidato racional en `candidate31.py`:

    n=floor(c/1169), K=100n
    tamaños: (24,93,147,172,147,93,24)n
    alturas ideales: (158,192,192,158)n
    desplazamientos posibles: (5,0,14,43)n

Este candidato conserva simetría y las proporciones de la búsqueda optimizada de etapa 30. La brecha continua de theta=0 es -0.017321 en R=11.69 y -0.016495 en R=11.725, frente al pequeño margen positivo del perfil anterior. Es el candidato para el siguiente certificado, no un perfil formalizado en esta etapa.

## Verificación y reproducción

Nueve módulos Lean 4.24.0, Mathlib v4.24.0, compilados localmente. Ningún sorry, admit, axioma nuevo ni sorryAx. Los teoremas algebraicos genéricos dependen sólo de propext, Classical.choice y Quot.sound; los cálculos racionales/naturales finitos y los resultados heredados añaden Lean.ofReduceBool y Lean.trustCompiler (native_decide).

- Orden31: orden de la asignación minimizadora y dos lemas de cortes.
- Cancela31: cancelación logarítmica exacta.
- Datos31: certificado de la retícula variable y dual p=3.
- CotaAcopla31: coeficiente 16.284 y aplicación incondicional.
- Conjunta31: desigualdad de momentos y residuos sobre el mismo conjunto.
- Variable31: mejora binaria dependiente de delta.
- Adaptada31: combinación simultánea adaptada.
- Log31: razón logarítmica y suelo 70.4395.
- Region31: región de parámetros y reducción condicional.

Extraer la distribución de etapa 29 (carpeta hermana), añadir los módulos y scripts de etapa 30 y etapa 31 a su raíz. En el proyecto resultante:

    lake update
    lake exe cache get
    JOBS=2 lake env bash verificar31.sh

Con las etapas anteriores ya compiladas: `lake env bash verificar31.sh solo31`.
Los scripts Python son diagnósticos; deben ejecutarse con las carpetas `libre29`, `libre30` y `libre31` hermanas, y NumPy/SciPy instalados.

El estado de reducción incondicional continúa siendo u ∈ {3,5,7,9,15} en la rama descendente; queda además la orientación inversa.

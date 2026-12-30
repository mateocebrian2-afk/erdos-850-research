# Erdős 850 · etapa 30: ventana de Newton y siete bloques

Autor: Mateo Cebrián Fraile. Investigación matemática, exploración numérica y formalización asistidas por ChatGPT (GPT-6.2). **Resultado parcial; no es una solución del problema 850, ni todavía una exclusión de u=15.**

## Resultado incondicional, verificado por Lean

En la rama descendente `Baja23 p q a b c d t 15`, sea

    n = floor(c/1152), K = 100 n, N = 700 n.
    n >= 339.

Se elige un menor entero no nulo con siete bloques de tamaños
`(23,93,149,170,149,93,23)n`, cuatro columnas de alturas
`(161,189,189,161)n + 6` y desplazamientos `(3,0,14,39)n`.
Se normaliza extrayendo las potencias mínimas independientes de B y −3.

Sobre **el mismo entero D != 0**, el teorema `sevenWindowArithmetic` de Lean prueba:

    v_2(|D|) >= 43.952 K²
    v_3(|D|) >= 0.124 K²
    v_5(|D|) >= 0.292 K²
    log |D| >= 44.825 K² log 2.

La valoración de 2 se expresa en Lean mediante una divisibilidad
`2^a | 2^b det(M)` y la desigualdad real `43.952*K^2 ≤ a-b`;
la potencia normalizadora es impar, y `combine35` transfiere conjuntamente
las tres ganancias al logaritmo del entero normalizado. El teorema
`Cubic850.N30.preparedWindow15` proporciona ese menor para cualquier
hipotética solución, sin hipótesis analíticas adicionales.

## La mejora nueva: dos pesos de Newton + ventana truncada

Para el vector de Newton C_g(k,f), las dos divisibilidades conocidas
proporcionan

    v₂(C_g(k,f)) >= costB(g) + max(f, floor(g/4)),
    costB(g) = 2g + floor(g/2).

Aquí la notación de valoración se interpreta como divisibilidad incluso
cuando el coeficiente es cero. Definimos

    clip_{A,B}(x) = min(max(x-A,0), B-A).

La función clip es creciente y 1-Lipschitz. Por tanto

    max(f,x) >= f + clip_{A,B}(x) - clip_{A,B}(f).

Escalando cada fila por 2^(L-(f-clip(f))) se extrae de cada columna
de Newton el peso L+costB(g)+clip(floor(g/4)), y del determinante
se descuenta exactamente L+3f+clip(f) por fila si L cubre todos
los órdenes de derivación.

La elección A=79n, B=107n, L=170n mejora la cota binaria anterior
43.925 K² a 43.952 K². La suma del déficit de la ventana se controla
exactamente por

    Σ_{g<G} (B-A-clip(floor(g/4))) ≤ 2(B-A)(A+B+1).

La cota de energía resultante en `binaryWindow7` es válida para
todos los n>=339, c>=1152n, no únicamente en el límite continuo.
El incremento de 0.027 K² se conserva tras reunir las valoraciones
de 3 y 5: 44.798 -> 44.825 K² log 2 con el mismo perfil.

La identidad genérica de cuadrados de dos vías conserva TODAS las
poblaciones de columna:

    Σ_{k,v} x_{kv}² >= Σ_k S_k²/R + Σ_v (C_v-N/R)²/W,

donde S_k son las sumas por filas y C_v las sumas por residuos.
Se prueba con la identidad de varianza por fila y Cauchy por columna.

`coupledPrime3` formaliza, de forma genérica, la dualidad que combina
el premio cuadrático de las clases y el exponente residual P-b del
monomio de −3. Permite coeficientes λ_{kv}, desplazamientos s_k
y una envolvente inferior U_j arbitrarios. Se necesita aún certificar
los datos concretos de esa envolvente y la normalización P-b para
obtener la ganancia numérica acoplada en este perfil.

## Exploración numérica: separada de la demostración

En el perfil racional anterior, tomando el límite continuo R=c/K=11.52,
48 momentos de Chebyshev y la optimización acoplada de 3, la nueva
ventana aumenta el suelo CONTINUO de 44.878249 a 44.905129
(en unidades K² log 2). El suelo continuo acoplado no es el
teorema finito 44.825.

| θ=t log 3/log q | Techo numérico | Brecha antes de la ventana | Brecha después |
|---:|---:|---:|---:|
| 0 | 44.895937 | +0.017688 | −0.009192 |
| .125 | 44.871265 | −0.006984 | −0.033864 |
| .25 | 44.846354 | −0.031895 | −0.058775 |
| .375 | 44.821113 | −0.057135 | −0.084015 |
| .5 | 44.796014 | −0.082235 | −0.109115 |
| .625 | 44.771737 | −0.106512 | −0.133392 |
| .75 | 44.747141 | −0.131108 | −0.157988 |
| .875 | 44.724078 | −0.154171 | −0.181051 |
| 1 | 44.700400 | −0.177849 | −0.204729 |

La segunda búsqueda optimizada con la ventana presenta una brecha
numérica de −0.017707 en θ=0 con R≈11.693892 y otro perfil.
Esta búsqueda no modifica el esquema racional formalizado arriba.

Son muestras puntuales, no un certificado para los valores intermedios;
θ=0 y θ=1 son extremos del intervalo límite, no soluciones admisibles.
Hay que controlar los redondeos, la variación de c/K, el acoplamiento
cuantitativo, las constantes logarítmicas y la envolvente superior
de momentos. `scanWindow30.py` reproduce la exploración, no es
dependencia de ningún teorema. `optZero30.py` y `optWindow30.py` son
búsquedas adicionales de perfiles. No deben interpretarse como pruebas.

## Módulos verificados

- Peso30: peso binario para cualquier perfil y número de bloques.
- Binaria30: energía dual genérica y suma exacta de órdenes.
- Tabla30: desigualdad cuadrática de dos vías y capacidad variable.
- Perfil30: perfil racional y selección de un menor entero no nulo.
- Primos30: valoraciones simultáneas 3 y 5.
- Cota30: suelo previo 44.798 y aplicación a Baja23.
- Acopla30: dualidad aritmética que incorpora el monomio residual.
- Ventana30: peso Newton truncado general.
- EnergiaVentana30: certificado exacto de energía 43.952.
- CotaVentana30: suelo final 44.825, las tres valoraciones explícitas y aplicación incondicional.
- Reticula30: cuadratura de envolventes semiconvexas para cualquier retícula de alturas independientes.

Lean 4.24.0, Mathlib v4.24.0. Todos los módulos anteriores fueron
compilados localmente sin sorry/admit ni axiomas nuevos. Los teoremas
de valoración y cotas usan propext, Classical.choice y Quot.sound.
preparedWindow15 hereda Lean.ofReduceBool y Lean.trustCompiler
por resultados finitos de etapas anteriores.

## Reproducción

Los módulos de esta etapa se añaden al proyecto de la etapa 29
(`../2026-12-30-stage29/Residuo15_850_fuentes.zip`). Extraerlo, copiar
los archivos .lean, orden30.txt y verificar30.sh de esta carpeta
a la raíz de la extracción. Instalar la versión Mathlib fijada
por el lakefile del paquete original.

    lake update
    lake exe cache get
    JOBS=2 lake env bash verificar30.sh

Si ya está compilada la etapa 29, usar `lake env bash verificar30.sh solo30`.
Los logs acreditan la comprobación local; los scripts de exploración
utilizan NumPy y SciPy. Para reproducirlos con el layout local,
colocar los scripts de esta etapa en `libre30` y los scripts
shape15.py y coupled15.py de la etapa 29 en `libre29` (carpetas hermanas).

## Por resolver

Cerrar el techo superior de la retícula variable y certificar el
acoplamiento de 3 en el intervalo completo. Después quedan u=3,5,7,9
en la orientación descendente y la orientación inversa.

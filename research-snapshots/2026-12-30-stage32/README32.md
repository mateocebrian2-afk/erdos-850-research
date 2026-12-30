# Erdős 850 · etapa 32: perfil racional de siete filas y diez momentos

Autor: Mateo Cebrián Fraile. Investigación matemática, exploración numérica y formalización asistidas por ChatGPT. **Avance parcial: ni u=15 ni el problema completo están resueltos.**

## Nuevo descarte incondicional

`Cubic850.N32.Slabs.exclusionHigh15`, en `Final32.lean`, ha compilado sin sorryAx:

    Baja23 p q a b c d t 15  =>  t < 22 * floor(c/1169).

El techo 71.100 K² log 2 es menor que el suelo uniforme 71.1041 K² log 2; como delta >= 0, se obtiene la contradicción. El certificado cubre T=t/K >= .22; las restricciones presupuestarias muestran T <= .48. No es una exclusión de todo u=15. Todos los lotes y el ensamblaje final han compilado localmente; cada desigualdad de los 26 intervalos se verificó además mediante Fraction.

## Nuevo perfil y presupuesto

Para toda hipótesis descendente `Baja23 p q a b c d t 15`, se pone

    n = floor(c/1169), K = 100 n, delta = c - 1169 n.
    n >= 334, 0 <= delta < 1169.

Siete tamaños de bloque:

    (24,93,147,172,147,93,24)n; N=700n.

Cuatro columnas de alturas (158,192,192,158)n+6 y desplazamientos (5,0,14,43)n. El menor seleccionado no necesita contener todos los 700n+24 puntos de la retícula.

La cota inferior de `preparedSharp15` para el determinante real no nulo, con la normalización horizontal retenida, es

    log|det I| + Lmax log q
        > (71.1041 K² + 1.209 K delta) log 2.

Sus tres coeficientes certificados son 44.2284 para la valoración de 2, 16.5257 para el acoplamiento de 3 tras cancelar la mínima potencia vertical, y 0.2942 para 5. No se compara directamente con el suelo del entero totalmente normalizado.

## Certificado analítico

Para T=t/K en [0.22,0.48], se cubren 26 intervalos de ancho .01. El presupuesto usa c/K<=11.725 y la desigualdad 15 log q + (t+15)/2 log 3 <= c log 2. Cada intervalo i tiene A_i=(11.725-1.5849624 low_i/2)/15 y F_i=(15.45135+high_i/2)/2.

- Transporte horizontal centrado <= 10.0304 K; suma de alturas físicas <= 7.21127 K². Se controla explícitamente el error de sustituir log 3/log 2 por 1.584964.
- Diez momentos de Chebyshev con rho=0.9999 y un dual cuadrático, siete grupos y 70 coeficientes por intervalo.
- Cota de la segunda derivada de Chebyshev para todo grado n: |T_n''(x)| <= n²(n²-1)/3 en [-1,1]. No se requiere aproximación espectral ni un lema específico para cada grado.
- Envolvente máxima no negativa de los scores en ambos extremos de T, corrección semiconvexa y cuadratura de trapecios de 512 intervalos por columna. Se incluye el error de discretización de la retícula real.
- Coste factorial, diagonal y expansión de Laplace incluidos. El total usa aritmética racional exacta.

`techoSlab` prueba la cota superior 71.100 K² log 2 a partir de las comprobaciones racionales de cada intervalo. `exclusionHigh15_from_checks` enlaza esta cota con el suelo y demuestra t < 22 floor(c/1169) a partir de las 26 desigualdades finitas. `exclusionLast15` (en `LastCierre32.lean`) es un descarte independiente de la zona t>47 floor(c/1169).

El programa `exact32.py` verifica independientemente todas las tablas con Fraction, sin coma flotante. Las cotas superiores redondeadas hacia arriba están en exact32.log. El mayor valor es 71.099428 (intervalo inicial), menor que 71.100 y que el suelo uniforme 71.1041. Los scripts de optimización son sólo generadores de candidatos: no constituyen una prueba.

El verificador nativo está acelerado mediante `fastTotal_eq` y `turboTotal_eq`: cachea los momentos calculándolos por recurrencia, y evita recalcular dos veces los mismos puntos de la cuadratura. Ambas igualdades son verificadas en Lean. Cinco lotes independientes de cinco intervalos y la comprobación del último intervalo permiten certificar exactamente los 26.

## Próxima región

Para los T pequeños, `budgetEndpoints` demuestra que una suma ponderada no negativa de envolventes de funciones afines en A, más términos lineales, puede compararse con un suelo afín verificando sólo los extremos del presupuesto. Esto sugiere recuperar el resto real de c en el techo también; los coeficientes duales y los nodos deben permanecer fijos al interpolar A. Aún no se ha construido el certificado de la región T<.22. La región restante descendente sigue incluyendo u=3,5,7,9 y los T pequeños de u=15; queda asimismo la orientación inversa.

## Reproducción

Lean 4.24.0, Mathlib v4.24.0. Añadir los módulos a la distribución de etapa 29 y las etapas 30 y 31; ejecutar

    lake env bash verificar32.sh

o, con todas las etapas anteriores ya compiladas, `lake env bash verificar32.sh solo32`.
El script compila los cinco lotes racionales en paralelo. Se incluyen logs y SHA256SUMS32. Los 29 módulos han compilado. No contienen sorry, admit ni axiomas nuevos, y los logs de #print axioms no contienen sorryAx. Los cálculos finitos usan native_decide (Lean.ofReduceBool y Lean.trustCompiler); los lemas puramente analíticos no introducen axiomas nuevos.

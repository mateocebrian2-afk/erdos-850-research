# Erdős 850 · Techo13 y los dos momentos

Estado de la investigación a 30 de diciembre de 2026. La nota Seis850.pdf explica el nuevo argumento. Esta entrega añade 22 módulos a los 824 de la anterior, documentada en README25.md.

## Resultados

En Family850 se consideran los primos p ≥ 5 y q ≥ 11, a,c ≥ 3, 6 ∣ b, b > 0, d ≥ 5, r > 0, u ≥ 3 impar, t > 2u y las ecuaciones

    2^a p^b + 1 = 3^r q
    2^c p^d + 1 = 3^t q^u

- Cubic850.N13V.techo13 en Techo13Completo.lean demuestra íntegramente la proposición Techo13 de Caja13V.lean. La cota superior 24,60 contradice la cota inferior 24,64 del mismo logaritmo normalizado.
- Cubic850.seis850 elimina u=13 sin hipótesis analíticas adicionales en la rama d<b de Family850. Queda u ∈ {3,5,7,9,11,15}.
- Cubic850.orientaciones26 conserva las dos orientaciones, r=1, p>10^8 y t<2p.
- Cubic850.P60.balance26 demuestra que quedan 11 595 combinaciones de clase proyectiva y exponente (2 513 menos).
- Cubic850.Momentos26.cotaGeneral en CotaGeneral26.lean demuestra una estimación con dos momentos para determinantes binomiales agrupados con tamaños de bloque arbitrarios. Su hipótesis hR expresa el control del coste de cada asignación. La desigualdad es reutilizable.
- Cubic850.N13V.tresPreparados en Tres850.lean prepara simultáneamente el argumento para 11,13,15 a partir de Baja23, con el perfil (3,6,7,6,3)K/5 y K=5⌊c/46⌋. Demuestra existencia del menor no nulo, las cotas de los parámetros y las cotas inferiores respectivas 24,33, 24,64 y 22,77 en unidades de K² log 2.

Solo u=13 queda excluido en esta entrega. Las cotas superiores escritas de la misma familia de estimaciones para los tres exponentes son <24,876, <24,410 y <24,166, respectivamente. El cálculo racional de momentos26/Comparacion26.py comprueba sus constantes; no es una formalización Lean del techo para 11 ni para 15. No se afirma optimalidad del perfil ni del método. La otra orientación, c<a y d>(u+2)b, sigue abierta.

## Verificación y reproducción

Lean 4.24.0, Mathlib v4.24.0, Bash, leanc, herramientas GNU y sistema de archivos sensible a mayúsculas.

    sha256sum --quiet -c SHA256SUMS
    lake update
    lake exe cache get
    JOBS=3 lake env bash verificar26.sh
    python3 momentos26/Comparacion26.py

Si los objetos de la etapa anterior ya están compilados, usar:

    JOBS=3 lake env bash verificar26.sh solo26

Los módulos de orden26.txt que comparten una línea pueden compilarse en paralelo. Se compilaron los 22 módulos nuevos sobre los objetos verificados anteriormente; no se ha reconstruido de cero todo el repositorio en esta entrega. logs contiene los resultados de #print axioms. No se añadieron postulados ni pruebas incompletas. techo13, cotaGeneral, aritmetica11 y aritmetica15 dependen de propext, Classical.choice y Quot.sound. seis850, orientaciones26 y tresPreparados reutilizan además Lean.ofReduceBool y Lean.trustCompiler de las evaluaciones nativas anteriores.

Las copias de módulos Lean independientes requieren las importaciones de este paquete completo. Para reproducir la nota, ejecutar dos veces xelatex Seis850.tex con las fuentes Latin Modern.

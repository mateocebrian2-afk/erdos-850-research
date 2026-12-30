# Erdős 850 · Criba del determinante y cota u ≤ 21

La nota en español está en CribaDelta850.pdf. Este directorio contiene el proyecto acumulado de 786 módulos Lean, 64 de ellos nuevos. README23.md documenta el estado anterior.

## Enunciado y alcance

En Family850 se consideran los primos p ≥ 5 y q ≥ 11 y exponentes positivos con a,c ≥ 3, 6 ∣ b, d ≥ 5, u ≥ 3 impar, t > 2u y

    2^a p^b + 1 = 3^r q
    2^c p^d + 1 = 3^t q^u

Cubic850.cribaDelta850 en CribaDelta850.lean parte de la pertenencia a esa familia y de d < b. Deduce r = 1, todo Descenso23 y u ≤ 21. Hay 10 valores impares de u entre 3 y 21. La criba elimina 111 006 combinaciones de clase modular y u sobre 138 240. El resto de la rama y la otra orientación c < a con d > (u+2)b siguen abiertas.

## Guía de las pruebas

- Fin24.lean aplica Cierre27.lean y Cierre6.lean. Los módulos Transporte24 y Transporte6 controlan conjuntamente los dos términos del determinante. Monico24 y Factorial24 añaden las contribuciones de 5 y 23 para excluir u = 25 y 23.
- E24.variable24 en Variable24.lean añade el factor (f/H)! con división entera a u^(f/H) por fila, incluso con tamaños arbitrarios de bloque. La interpolación auxiliar de Escala24 y PorFilas24 no exige multiplicidades uniformes.
- Proyeccion24.lean transporta las exclusiones de 25 290 pares coprimos a familias de congruencias en b y d sin cota de tamaño.
- Potencia24, Cociente24, Fermat24, Comun24, Paralelo24 y Simple24 controlan los divisores de Δ = bc − ad, incluidos los que dividen el máximo común divisor de b y d. Periodo24 comprueba las condiciones en 7 y 13 y Simple24 la de 5. CierreCinco24 trata el caso 5 ∣ gcd(b,d).
- P24.correct demuestra la validez de la criba módulo 15 120. Filas24 comprueba el efecto de añadir los dos filtros de Δ sobre los diez exponentes. Ejemplo24 excluye u = 3 y 95b ≡ 6d en ese módulo.
- P60.cover y P60.correct en Proyectiva60.lean prueban la cobertura y la validez del descarte módulo 60 480. Reps60, Unicidad60 y Datos60 verifican el número de representantes, la unicidad para el par reducido, la existencia de exponentes arbitrariamente grandes en cada clase y los recuentos por u. Uniforme60.lean certifica 54 clases excluidas para los diez exponentes, incluida b ≡ 18d. El recuento 27 234 es el complemento de este ensayo concreto, antes de cruzarlo con otros filtros.
- L24.barrera24 en Barrera24.lean construye testigos primos para las dos congruencias con cualquier módulo fijo. El módulo puede ser par o múltiplo de 3. También cumple 2Δ ∣ q−1. No impone las dos igualdades enteras ni todos sus corolarios. Usa el teorema de Dirichlet disponible en Mathlib.

## Reproducción

Con Lean 4.24.0, Mathlib v4.24.0, Bash, leanc y utilidades GNU, ejecutar dentro del directorio descomprimido en un sistema de archivos que distinga mayúsculas de minúsculas.

    sha256sum --quiet -c SHA256SUMS
    lake update
    lake exe cache get
    JOBS=3 lake env bash verificar24.sh

El script compila primero las etapas anteriores. Si ya se ha ejecutado verificar23.sh en el mismo directorio y se conservan los objetos y libMotor19.so, se pueden ejecutar solo los 64 módulos nuevos.

    JOBS=3 lake env bash verificar24.sh solo24

El archivo orden24.txt da los niveles de dependencias. Los módulos de una línea se pueden compilar en paralelo. Se puede reducir JOBS en máquinas con poca memoria. Para reproducir las comprobaciones nativas se debe usar el script con el complemento libMotor19.so. Los registros de referencia no vacíos están en logs y los de la nueva ejecución en registros. La evaluación de tablas usa native_decide y, por ello, el teorema principal depende de Lean.ofReduceBool y Lean.trustCompiler, además de propext, Classical.choice y Quot.sound. Los lemas cierre27, cierre6, variable24 y barrera24 dependen solo de estos tres últimos. Los nuevos módulos no contienen sorry ni axiomas añadidos.

Para regenerar el informe, ejecutar dos veces xelatex CribaDelta850.tex con las fuentes Latin Modern.

## Exploración separada de u = 17, 19, 21

La carpeta exploracion24 reúne los ensayos de parámetros, con aritmética racional mediante Python 3. Se reproducen desde esa carpeta con las siguientes órdenes.

    python3 Plan19_24.py
    python3 Pesos24.py

Los márgenes se refieren a las fórmulas propuestas. La prueba de divisibilidad para bloques variables ya está formalizada. Quedan por justificar las cotas completas para estos bloques y su ensamblaje con la no anulación. Los ensayos no intervienen en el teorema principal y los tres exponentes se mantienen abiertos.


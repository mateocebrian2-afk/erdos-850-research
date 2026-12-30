# Erdős 850 · La rama descendente

La nota de seis páginas está en Descenso850.pdf. Este directorio incluye el proyecto anterior completo. Su guía de lectura es README20.md. La presente revisión añade 77 módulos, sin cambiar las fuentes Lean anteriores.

## Qué se ha demostrado

Family850 se define en Finitud850.lean. Se consideran primos p ≥ 5 y q ≥ 11, exponentes positivos con a,c ≥ 3, 6 ∣ b, d ≥ 5, u ≥ 3 impar, t > 2u y las ecuaciones

    2^a p^b + 1 = 3^r q
    2^c p^d + 1 = 3^t q^u

- Estructura850.lean es el punto de entrada para la familia entera. Cubic850.estructura850 da r = 1, p > 10^8, t < 2p, p ∤ t−u, la cota 3^t q^u ≤ 3^(32(2p)^3), Strip850 y las dos orientaciones. Cubic850.restoDescendente850 solo añade d < b a la pertenencia a la familia. Cubic850.excluido29_850 contradice en esa rama u ≥ 29.
- Descenso850.lean enumera las conclusiones de Cubic850.Descenso23 y demuestra Cubic850.descenso850 a partir de Baja23, que incorpora r = 1 y d < b. En particular B = b/gcd(b,d) ≥ 1002, 3^t < q, 26bu < c y u ≤ 27. Los campos orders, lift y nextLift dan los órdenes para todas las potencias de q y los criterios para productos mixtos hasta q^(u+1).
- La otra orientación mantiene c < a y d > (u+2)b. No se resuelve el problema general. El rango B ≥ 1002 no está descartado.

## Reproducción

Se usaron Lean 4.24.0, Mathlib v4.24.0, Bash, leanc, Python 3 y utilidades GNU. En una copia limpia del directorio descomprimido, ejecutar

    sha256sum --quiet -c SHA256SUMS
    lake update
    lake exe cache get
    JOBS=3 lake env bash verificar23.sh

El script reproduce primero las etapas anteriores, incluida la criba de la rama creciente. Una vez ejecutado verificar20.sh y conservados los objetos y libMotor19.so, se pueden comprobar solo los 77 módulos de esta entrega con

    JOBS=3 lake env bash verificar23.sh solo23

Usar los scripts para compilar las comprobaciones nativas con sus módulos auxiliares. El orden de los nuevos módulos está en orden23.txt. Cada línea admite compilación en paralelo. Se incluyen los registros no vacíos en logs. La compilación genera una copia local en registros y compara las salidas. Para el PDF, ejecutar dos veces xelatex Descenso850.tex con las fuentes Latin Modern disponibles.

## Qué comprueba cada parte

1. General23 y AlturaP23 obtienen las cotas comunes mediante Cubo23, Inversa23 y Directa23. Sus pruebas dependen solo de propext, Classical.choice y Quot.sound.
2. Puente23 y Enlace23 relacionan las ecuaciones con las pruebas aritméticas del árbol. Lote23 define el predicado ejecutable. Planes23, PlanesMas23 y PlanesMil23 cubren los 166 múltiplos de 6 hasta 996. Se comprueban 25 290 pares coprimos reducidos y 354 060 ternas. Criba23 y Mil23 justifican sucesivamente 3^t < q² y 3^t < q.
3. Ventana23 y Umbral23 descartan p ≤ 10^8 mediante la prueba módulo p³. Cuadro23, Veintinueve23 y Fin29 eliminan u = 29 usando la nueva altura y el tamaño de los primos.
4. Signo23, IndiceTotal23, Orden23 y Grupo23 dan la rigidez, los órdenes y los tamaños de los subgrupos a partir de 3^t < q². Identidad23, Lte23, Elevacion23, PasoExtra23 y OrdenL23 tratan las elevaciones. La hipótesis de altura se descarga en Descenso850.
5. Los cálculos finitos usan native_decide. Por ello intervienen Lean.ofReduceBool y Lean.trustCompiler en los teoremas finales. Los archivos individuales muestran los axiomas de los resultados principales. No hay sorry ni axiomas añadidos en los módulos nuevos.

## Controles auxiliares

Los planes ya están escritos en Lean. Para reproducir aparte la elección de primos auxiliares y contrastar la ventana de primos con C++17 se pueden usar

    bash reproduccion23/regenera23.sh parte1
    bash reproduccion23/regeneraMil23.sh parte2
    for f in parte1/*.lean parte2/*.lean; do cmp "$f" "$(basename "$f")" || exit 1; done
    g++ -O3 -std=c++17 reproduccion23/contraste23.cpp -o contraste23
    ./contraste23 | diff -u reproduccion23/contraste23.txt -

Los directorios parte1 y parte2 deben ser nuevos. Los programas auxiliares no intervienen en las demostraciones Lean. Cada plan se valida y se vuelve a evaluar en Lean, incluidas las pruebas de primalidad, los períodos, las tablas y la exclusión de todas las ramas.


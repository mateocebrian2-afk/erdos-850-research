# Erdős 850 · Siete valores de u en la rama d < b

La nota Siete850.pdf explica el argumento. En este directorio están los 786 archivos Lean de la etapa anterior y los 38 nuevos. README24.md documenta el estado previo. Los archivos .lean separados son puntos de entrada y requieren las importaciones del paquete completo.

## Teorema principal

En Family850 se consideran los primos p ≥ 5 y q ≥ 11 y exponentes positivos con a,c ≥ 3, 6 ∣ b, d ≥ 5, u ≥ 3 impar, t > 2u y

    2^a p^b + 1 = 3^r q
    2^c p^d + 1 = 3^t q^u

Cubic850.siete850 en Siete850.lean parte de esta familia y de d < b. Deduce r = 1, u ≤ 15, u ∈ {3,5,7,9,11,13,15} y las condiciones de CribaDelta24. No exige una cota superior para p. El teorema Cubic850.orientaciones25 conserva la segunda posibilidad c < a con d > (u+2)b. El problema general queda abierto.

- Cierre25.lean reúne las dos cotas incompatibles para u = 17, 19, 21. El perfil de multiplicidades es (2,5,7,7,7,5,2)K/5. La contribución del primo 7 es la que se usa cuando u = 21.
- Fin25.lean deduce las hipótesis del argumento de determinantes a partir de Baja23 para u ≥ 17 y aplica el límite previo u ≤ 21.
- Balance25.lean actualiza la criba proyectiva módulo 60 480. Quedan 14 108 de las 27 234 combinaciones de clase y exponente que sobrevivían a la etapa previa. Cada clase puede representar infinitos pares de exponentes. El recuento no implica la existencia de ninguna solución.

## Resultado adicional para u = 13

Los 24 módulos que culminan en Siete850.lean son independientes de los 14 de esta extensión. En Paso13V.lean, Cubic850.N13V.aritmetica13 demuestra la cota inferior 24,64 del logaritmo normalizado mediante las contribuciones 21,81 y 2,83. En Caja13V.lean se define Cubic850.N13V.Techo13, la cota superior 24,60 que falta formalizar.

Trece850.lean demuestra Cubic850.trece_condicional y Cubic850.seis_condicional850 con Techo13 como hipótesis explícita. La demostración escrita de una cota más fuerte, inferior a 24,410, se desarrolla en momentos13/CotaReal13.md. El programa momentos13/CotaReal13.py comprueba sus constantes por aritmética racional. El paso analítico completo sigue pendiente en Lean.

## Reproducción

Usar Lean 4.24.0, Mathlib v4.24.0, Bash, leanc, herramientas GNU y un sistema de archivos que distinga mayúsculas de minúsculas. Desde esta carpeta, en una copia limpia, ejecutar

    sha256sum --quiet -c SHA256SUMS
    lake update
    lake exe cache get
    JOBS=3 lake env bash verificar25.sh
    python3 momentos13/CotaReal13.py

La última orden no requiere paquetes adicionales. Ejecutar Python sin optimización para habilitar las aserciones. La salida de referencia está en momentos13/salida.txt.

El script compila primero las etapas previas, incluido el complemento para los cálculos nativos. Si ya se ejecutó verificar24.sh en este directorio y se conservan los objetos y libMotor19.so, se pueden compilar solo los 38 módulos nuevos.

    JOBS=3 lake env bash verificar25.sh solo25

orden25.txt agrupa en cada línea los módulos que pueden compilarse en paralelo. Se puede reducir JOBS si la memoria es limitada. Los registros de referencia no vacíos están en logs y los de la nueva ejecución en registros. Para generar la nota, ejecutar dos veces xelatex Siete850.tex con las fuentes Latin Modern.

## Comprobaciones de esta entrega

Se compilaron los 38 módulos nuevos sobre los objetos ya compilados del proyecto anterior. Se revisaron las dependencias con #print axioms. Cubic850.N25.cierre25 y Cubic850.N13V.aritmetica13 solo dependen de propext, Classical.choice y Quot.sound. El teorema global de la rama incorpora Lean.ofReduceBool y Lean.trustCompiler porque reutiliza comprobaciones anteriores con native_decide. Los 38 módulos nuevos no contienen sorry ni axiomas añadidos.

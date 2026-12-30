# Erdős 850 · Tres alternativas y reducción a dos estimaciones

La entrada principal es Dos850.lean. El archivo Dos850.pdf explica el argumento y sus límites. Los resultados se refieren a la orientación descrita por Cubic850.Case850. Las letras son enteros positivos, p ≥ 5 y q ≥ 11 son primos, 3 ≤ a ≤ c, 6 ∣ b, b < d, u ≥ 3 es impar y t > 2u. Las ecuaciones son

    2^a p^b + 1 = 3^r q
    2^c p^d + 1 = 3^t q^u

## Resultados

- `cobertura19` demuestra `CoberturaRestante18`. Los 212 bloques y los 20 planes cierran la premisa finita de `sinCortes850`. El enunciado más amplio `CoberturaAlta18` no se necesita. No se afirma que se haya demostrado esa versión más amplia.
- `pade19_general` prueba la identidad de Padé, los signos y ambas desigualdades de tamaño. El lema `gapStrip19` con `pade19_completo` prueba la separación para p ≥ 40000, t < 2p, u ≥ 256 y 2^(2c) ≤ 3^t q^u. La formulación `separacion850` obtiene la franja de p y t con la sola hipótesis ternaria.
- `alternativas850` deduce de Case850 las tres posibilidades de la página 2 del informe. `excesoBinario850` impone u ≥ 39, c ≥ 24576, 3^t q^u < 2^(2c) y q^38 ≤ 2^c si 3^t ≤ p^1000. Ambos teoremas prescinden de hipótesis analíticas.
- `soloTernaria850` y `soloBinaria850` precisan lo que se deduce con una de las dos estimaciones. `noIncreasingTwo850` excluye la rama bajo TernaryStrong850 y BinaryShift850. Estas dos proposiciones de Finitud850.lean siguen abiertas en este desarrollo. El problema general permanece sin resolver aquí.

Se conservan los resultados históricos, entre ellos `noIncreasingHeights850` con las cuatro estimaciones de la vía anterior. Los módulos de reducción con sufijo R19 adaptan los argumentos previos a los datos locales de BaseAltura19.lean. Esta especialización evita depender de MatGeneral850 y GapStrong850. La exclusión de estas dos premisas en la rama creciente no demuestra sus versiones universales.

## Reproducción en una copia limpia

Se usa Lean 4.24.0 con Mathlib v4.24.0, leanc, Bash, Python 3 y herramientas GNU de línea de comandos. Ejecutar desde la raíz de la carpeta descomprimida, antes de modificar archivos

    sha256sum --quiet -c SHA256SUMS
    lake update
    lake exe cache get
    JOBS=3 lake env bash verificar19.sh

El script compila primero los módulos de las entregas previas. En una copia que ya ha completado verificar18.sh con sus archivos C generados, se puede ejecutar solo la fase nueva con `JOBS=3 lake env bash verificar19.sh solo19`. El tiempo de ejecución depende del equipo y del paralelismo. Los informes de compilación quedan en registros y se cotejan con logs. Ajustar JOBS a la memoria y núcleos disponibles. El modo recomendado es el script, que genera e importa el código nativo para las partes costosas.

No se incluyen archivos .olean ni bibliotecas .so. El objeto libMotor19.so se obtiene íntegramente del C generado por Lean. Los certificados grandes usan native_decide, con Lean.ofReduceBool y Lean.trustCompiler además de los axiomas habituales. La verificación de Padé y de la inferencia general que justifica cada bloque no depende del evaluador nativo. Para distinguir premisas explícitas de axiomas del entorno se imprimen tanto las firmas como las salidas de #print axioms en logs/Auditoria19.log.

## Mapa de la fase nueva

| Módulos | Contenido |
| --- | --- |
| Marco19, Inversa19, Identidad19, Coef19, PadeGeneral19 | Identidad en un anillo con un elemento nilpotente, especialización a enteros y cotas de los polinomios. |
| Extra19, Cota19, BaseAltura19, Pade850 | Reducción a primos grandes, comparación por potencias 45 y datos de altura en la orientación creciente. |
| Paso19, CajaDos19, FronteraDos19, ReduccionDos19 | Adaptación de los lemas de las entregas anteriores. Cada sección identifica el módulo de procedencia. |
| Alternativas19, Nucleo19 | Cota lineal de la altura y alternativas aritméticas en función de la cobertura. |
| RangoEval19, Rango19, Filtro19, Periodo19, Grupos19 | Rango de los exponentes, proyección, periodicidad y pertenencia al grupo correcto. |
| Fast19, FastProof19, Motor19, Valido19, Rapidez19 | Pruebas locales rápidas y demostración de que preservan todo candidato válido. |
| Arbol19, Enlace19 | Corrección del recorrido, de la agrupación y de la unión de intervalos. |
| Plan19B…, Check19B…, Scan19B…, Suma19T… | Datos, validación de planes, bloques y cobertura de cada B. |
| Cuenta19, Cobertura850, Dos850, Auditoria19 | Recuentos de contraste, cobertura sin premisas y enunciados finales. |

## Cómputos y procedencia

Cuenta19.lean reproduce el total de 4 078 702 ternas de goodD19 y los 11 444 pares de la tabla anterior cuyas ternas pasan ese filtro. De ellos, 10 736 pertenecen a B = 6. El total de pares es una cuenta de entradas filtradas. La demostración precisa la inclusión de las hojas en la tabla. No usa una hipótesis de igualdad de conjuntos ni los totales como premisas.

Los planes ya están incorporados en Lean. La carpeta planes contiene los datos originales de diseño y el generador opcional en C++17. Desde la raíz se pueden contrastar con `python3 planes/reproduce.py`. Para repetir también la búsqueda se usa `python3 planes/reproduce.py --rows altos/Testigos17.csv --jobs 3`. El script `python3 planes/contraste.py` comprueba la traducción de los planes a Lean, incluyendo la etapa de factor 1 que aplaza 577. Los archivos auxiliares de C++ pueden omitirse para la verificación formal.

README18.md documenta el estado precedente. Sus comentarios sobre la cobertura externa y sus cuatro hipótesis corresponden a Libre850.lean. La formalización y los resultados de esta entrega se encuentran en Dos850.lean.

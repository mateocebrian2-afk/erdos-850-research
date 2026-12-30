# Erdős 850 · Cierre de la rama creciente

La nota en español está en Creciente850.pdf. Los dos puntos de entrada son Creciente850.lean y Orientaciones850.lean. Se incluye el proyecto anterior completo, con su documentación histórica en README19.md y sus propias notas. Los objetivos que allí se describen como pendientes deben leerse a la luz de esta entrega.

## Enunciados

Consideramos primos p ≥ 5 y q ≥ 11, enteros positivos a, b, c, d, r, t, u, con 3 ≤ a, 3 ≤ c, 6 ∣ b, u ≥ 3 impar y t > 2u, que satisfacen

    2^a p^b + 1 = 3^r q
    2^c p^d + 1 = 3^t q^u

- `Cubic850.noIncreasingUnconditional850` descarta a ≤ c y b < d. `cierreCreciente850` expresa la misma conclusión a partir de Case850.
- `Cubic850.binaria850` demuestra la proposición completa BinaryShift850, incluido el caso de t par. `Cubic850.ternaria850` excluye las dos alternativas aritméticas de soloBinaria850 dentro de Case850. El argumento evita la premisa TernaryStrong850 y deja abierta su versión universal.
- `Cubic850.descenso22` prueba que para 5 ≤ d < b se cumplen u ≤ 29 y 2^(10c) < q^313. El umbral 24576 no es una hipótesis.
- `Cubic850.extremosFuertes21` prueba para d ≥ 5 y c < a las cotas 2^c ≤ 4(t−u), d > (u+2)b y p^(ub) 2^(ua−c) 3^(t−u) < p^d.
- `Cubic850.orientaciones850` reúne los resultados para d ≥ 5. `familiaResidual850` parte de pertenencia a Family850. Siguen abiertas las dos orientaciones cruzadas. El problema general queda fuera del alcance de este teorema.

## Cómo verificar

Se usa Lean 4.24.0, Mathlib v4.24.0, Bash, leanc, Python 3 y utilidades GNU. En la raíz descomprimida, antes de modificar los archivos, ejecutar

    sha256sum --quiet -c SHA256SUMS
    lake update
    lake exe cache get
    JOBS=3 lake env bash verificar20.sh

El script reproduce las fases anteriores y después los 43 módulos de esta entrega, en el orden parcial de orden20.txt. Si se ha ejecutado verificar19.sh en la misma carpeta y se conservan los objetos compilados, para repetir solo los módulos nuevos se puede usar

    JOBS=3 lake env bash verificar20.sh solo20

El script compara los registros de esta fase con las salidas guardadas en logs. Si la máquina tiene poca memoria, se puede usar JOBS=1. Para las comprobaciones finitas de la fase anterior hay que seguir la ruta del script, que genera el código nativo desde los módulos Lean. El archivo comprimido incluye las fuentes y omite los objetos de compilación.

## Auditoría y mapa

La salida de `#print axioms` y los enunciados están en logs/Auditoria20.log. Los nuevos argumentos binario, ternario y de descenso solo usan propext, Classical.choice y Quot.sound. La unión con la cobertura anterior en `noIncreasingUnconditional850`, `orientaciones850` y `familiaResidual850` hereda Lean.ofReduceBool y Lean.trustCompiler por native_decide. Se han verificado los módulos nuevos sobre los objetos de la fase previa. La reconstrucción completa desde cero de la fase anterior no se ha repetido en esta entrega.

| Módulos | Función |
| --- | --- |
| Independencia20, NormalB20, NormalB21 | Selección y normalización de los menores. |
| Cambio20, Factoriales20, Cota20, Radio20, Cauchy20, Firma20, Firma21 | Cambio de base, costo de los factoriales y estimación real. |
| Newton20, Lift20, Det20, Dual20 | Expansión binaria, linealización, selección inyectiva de pesos y coste mínimo. |
| Lift21, Newton21, Det21 | Elevación ternaria y cota por el mismo principio de selección. |
| Bounds20, Techo20, Inicial20, Medio20, Infinito20 | Parámetros binarios en los tres rangos. |
| Bounds21, Rutas21, Parametros21, Techo21 | Alternativas de altura y control ternario para la ecuación. |
| Bounds22, Techo22, Inicial22, Medio22, Corto22, Cotas22, Resto22 | Segunda estimación binaria que usa p^d < q para d < b. |
| Banda20 | Lema adicional de Padé, independiente de la demostración principal. |

Los módulos numerados 20, 21 y 22 pertenecen todos a esta entrega. El texto usa el punto como separador decimal en las constantes de los certificados.

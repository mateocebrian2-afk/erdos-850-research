# Erdős 850 · Rama creciente sin cortes ternarios

Se consideran enteros positivos, p ≥ 5 y q ≥ 11 primos, 3 ≤ a ≤ c, 6 ∣ b, b < d, u ≥ 3 impar y t > 2u, con

    2^a p^b + 1 = 3^r q
    2^c p^d + 1 = 3^t q^u

La exposición principal es Libre850.pdf. La entrada Lean es Libre850.lean. Auditoria18.lean imprime las firmas y los axiomas de los resultados principales. El registro de esta comprobación está en logs/Auditoria18.log. El archivo README17.md documenta el estado precedente. Sus conclusiones se mantienen como lemas históricos.

## Qué está demostrado

- `reduceSinCortes850` y `dieciochoBases850` solo requieren `HeightsInputs850` además de las ecuaciones y sus hipótesis aritméticas. Una solución tendría b en {18,24,…,120}, d > 4b, d < 1000+u(b+2), u ≤ 255 y otras dos restricciones. Se han excluido en Lean 65 de los 83 valores de b de la reducción inicial, sin imponer ninguna cota superior para p.
- `exclusiones18` en Taylor18.lean elimina las familias de u = 161 y 417 que satisfacen sus hipótesis de congruencia y tamaño. Es un resultado sobre clases concretas. `Scan18.excluyeSeis`, aplicado al certificado completo y a la caja, excluye b = 6 para todos los u de la rama.
- `noIncreasingNoCuts850` añade a las cuatro estimaciones la proposición finita `CoberturaAlta18`, comprobada en C++17. `sinCortes850` admite la versión más pequeña `CoberturaRestante18`. Ninguno de los dos teoremas supone `Cuts850` o `Corte216Solo`. La aparición del número 216 en los intervalos previamente certificados no impone una desigualdad a la altura de una solución.
- Las cuatro estimaciones son `MatGeneral850`, `TernaryStrong850`, `GapStrong850` y `BinaryShift850`, definidas en Finitud850.lean. El trabajo no demuestra estas cuatro estimaciones y tampoco resuelve el problema general.

## Frontera exacta entre Lean y C++

`Alto18`, en Proyeccion18.lean, es una caja de seis coordenadas, sin p, q ni t. La premisa `CoberturaAlta18` afirma que todo punto que pasa las condiciones binarias y las pruebas locales con primos menores de 40000 llega a la lista `rowsAltosCert18`. La genera el programa de la carpeta altos. Lean demuestra la reducción a esa premisa y el descarte de todas las filas. La tabla, por sí sola, no certifica que el recorrido hasta ella sea exhaustivo. Esa es la parte externa que falta traducir a Lean.

La salida contiene 9666 filas comprimidas de 591 ternas reducidas, que se expanden a 19332 clases. `okAltosCert18` verifica los descartes y `fila18` prueba su validez. De las clases, 12632 caen por período y 6700 por comprobaciones locales en 26 primos adicionales. Los conteos detallados se incluyen en altos/Control17.log. No se requiere confiar en el generador de testigos para el descarte de una fila, pues Lean efectúa las comprobaciones.

La carpeta centros ofrece un segundo cálculo para b = 6,12. Su salida genera `rowsCentrosCert18`. La cobertura pequeña se demuestra en Lean mediante la caja anterior, las cotas de alturas y 27 bloques nuevos indicados en intervalos18.txt. Los valores con b = 12 y u ≥ 268 son imposibles por `tiempoProducto18`. La franja baja se cubre en Bajo18.lean mediante 81 módulos de intervalos y la comprobación separada de 14 ternas.

## Reproducción

Hace falta Lean y Mathlib v4.24.0, las herramientas de compilación de Lean, Python 3.9 o posterior, Bash y g++ con C++17. En un directorio limpio con acceso a las dependencias, ejecutar desde la raíz del paquete

    sha256sum --quiet -c SHA256SUMS
    lake update
    lake exe cache get
    JOBS=3 lake env bash verificar18.sh
    bash exterior18.sh

La compilación completa requiere tiempo. Si ya se ha ejecutado verificar_lean.sh en esta misma copia, con sus módulos y los ficheros C generados, se puede invocar `lake env bash verificar18.sh solo18`. No se distribuyen binarios. Los archivos .so usados para acelerar las decisiones nativas se generan con el compilador de Lean desde los propios módulos. No enlazan los programas externos de criba. Las salidas de `#print axioms` están en logs. Los certificados nativos dependen de `Lean.ofReduceBool` y `Lean.trustCompiler` además de los axiomas habituales. La parte de Taylor usa la reducción del núcleo y sus teoremas no dependen de estos dos axiomas nativos.

Para contrastar solo los descartes y la construcción de tablas desde los centros incluidos se puede ejecutar `bash exterior18.sh --solo-remate`. Este modo no repite la búsqueda de centros. El script completo trabaja en un directorio temporal, recalcula las dos tablas, contrasta los CSV y reconstruye los módulos de datos para compararlos byte a byte. El cálculo original en alto también se repitió por separado para cada B reducido y se cotejaron los dos CSV consolidados.

## Mapa de los módulos nuevos

| Módulos | Función |
| --- | --- |
| Alcance18, Especial18, Grande18 | Cotas de exponentes, exclusión por período con b ≥ 30 y condiciones para las dos expansiones |
| Poli18, Raiz18, Cert18, Estimacion18, Taylor18 | Cálculo polinómico, cancelación de potencias, pruebas exactas y comparación de tamaños |
| Caja18 | Reducción a un predicado finito sin estimaciones de corte |
| Control18, Remate18, CentrosCert18, AltosCert18 | Certificados para cada clase, incluidas las excepciones aritméticas |
| Filtro18, Explora18, Barrido18, Poda18, ValidaPoda18 | Búsqueda en árbol y prueba de conservación de la rama correcta |
| Extremos18, TotalCentro6, TotalCentro12 | Cierre de los intervalos de b = 6 y 12 y recuperación de intervalos anteriores |
| BaseBaja18, RamaBaja, Remates18, Bajo18 | Eliminación de b ≥ 18 con d < 4b |
| Proyeccion18, Banda18, Restante18 | Reducción por el máximo común divisor, nueva cota y formulación de la única cobertura pendiente |
| Libre850 | Enunciados finales y auditoría de axiomas |

El programa contraste18.py vuelve a contar las tres etapas mediante proyección directa de cada terna y eliminación de duplicados. Coincide con cuenta18.py.

Los archivos de la etapa anterior se conservan para que la compilación sea autónoma salvo las dependencias de Lean. Los nombres Altos17 y Remate17 de la carpeta altos corresponden a los programas de la criba alta actual. Son distintos del módulo histórico de Lean Remate16.

# Erdős 850 · Certificación de la caja finita

**Resultado.** El teorema `Cubic850.emptyBox850` demuestra `EmptyBox850`, que era la premisa finita pendiente en `Reduccion850.lean`. La demostración de la vaciedad no supone ninguna estimación de alturas. Utiliza la evaluación nativa de Lean 4.24.0 para los certificados.

El teorema principal `Cubic850.noIncreasingOneCut850` de Corte850.lean excluye, bajo `HeightsInputs850` y `Corte216Solo`, la familia de soluciones positivas de

    2^a p^b + 1 = 3^r q
    2^c p^d + 1 = 3^t q^u

con p ≥ 5 y q ≥ 11 primos, 3 ≤ a ≤ c, 6 ∣ b, b < d, u ≥ 3 impar y t > 2u. No se presupone una cota superior para p. Este resultado es condicional. El problema general queda abierto en este trabajo.

## Qué hipótesis quedan

En Finitud850.lean, HeightsInputs850 agrupa MatGeneral850, TernaryStrong850, GapStrong850 y BinaryShift850. En Amplia16.lean, Corte216Solo conserva una de las cinco implicaciones de Cuts850 para la altura ternaria. Se han eliminado los cortes 120, 98 y 86 por ampliación de dominio y el corte 144 mediante los dos intervalos que examina Frontera16. El resultado intermedio con dos cortes se conserva en Caja850.lean. Los lemas dosCortes16_of_cuts y solo16 relacionan las tres formulaciones. No se han formalizado aquí las demostraciones de las estimaciones restantes.

## Estructura de la verificación

| Módulos | Contenido |
| --- | --- |
| Reduccion850 y sus dependencias | Definición original de Box850 y reducción anterior. Las notas históricas se conservan en previo. |
| Amplia16, Cota16 | Reducción a Caja16 y cotas complementarias para b ≥ 48. |
| Base16, Bits16, Recorrido16 | Condiciones comunes, filtros aritméticos y conservación de la rama correspondiente al candidato. |
| Potencias16, Enlace16, Indice16, Local16 | Potencias modulares, índices en cuerpos primos, condiciones para omitir valores de x. |
| Datos16, Verificados16, Cert16, Ultimo16 | Verificación de las 23.380 entradas de cobertura. La tabla puede contener clases ya descartadas en niveles anteriores. |
| Cobertura16, Unir16 | Validez de cada intervalo y reunión de las siete familias iniciales. |
| PlanB, CheckB, Scan, TodoB | Planes y certificados de 56 intervalos con 590.824 ternas. partes.txt indica b, primer y último u, y número de ternas. |
| Extra16, MasB, Altos16 | Diez certificados para 2.484 ternas adicionales. |
| Caja850 | Vaciedad de la caja original, corolario con dos cortes y reducción a la región adicional. |
| Clases16, Remate16, Alternativa16 | Exclusión de las 46 clases finales y paso de la cobertura al teorema con un solo corte. |
| Puente17, Bits17, Recorrido17, Motor17, Cobertura17 | Conservación de candidatos en los dos intervalos nuevos de d. |
| Fila, PlanF, Region, TotalF | Evaluación y reunión de 31 bloques con 262.382 ternas. |
| Corte850 | Demostración de CoberturaFrontera16 y teorema final con un único corte. |

Para la ampliación se usa `Caja16` junto con las cotas de `cota16`. La comprobación no excluye por sí sola el predicado `Caja16` sin esas restricciones adicionales. El dominio intermedio tiene 593.308 ternas. Las 262.382 ternas nuevas para b = 18,24 tienen d > 4b, en un intervalo disjunto del anterior. El total asciende a 855.690. Las cifras cuentan ternas de exponentes, no pares de primos ni puntos de seis coordenadas. El recuento sirve de control. La cobertura se demuestra por intervalos y por inducción en el árbol.

## Reproducción en Linux

Usar Bash, Elan, Lean y Mathlib v4.24.0, las herramientas de compilación de Lean y Python 3.9 o posterior. Desde la raíz de la carpeta descomprimida, ejecutar en orden

    sha256sum --quiet -c SHA256SUMS
    lake update
    lake exe cache get
    lake env bash verificar_lean.sh

La compilación completa requiere un cálculo extenso. La variable JOBS limita el número de verificaciones nativas simultáneas. Por defecto se ejecutan tres. Para reducir el consumo de memoria usar `JOBS=1 lake env bash verificar_lean.sh`. Con el argumento `base` se detiene después de los lemas generales y la tabla final, sin repetir los 97 recorridos. Los registros de la nueva ejecución se escriben en registros y se contrastan con los de logs. La salida de log puede variar si se cambian las opciones o la versión del compilador.

El guion motor.sh compila seis módulos Lean con la opción -c y genera una biblioteca local con leanc. El verificador carga esa biblioteca durante los cálculos para acelerar la evaluación. El código C se genera en la máquina del revisor. El archivo comprimido no contiene bibliotecas dinámicas ni archivos .olean.

## Dependencias de confianza

La verificación usa `native_decide`. Los lemas de corrección de los filtros, el recorrido y la reducción analítica se han aislado del cálculo. Por ejemplo, `#print axioms Cubic850.block16_sound` solo da propext, Classical.choice y Quot.sound. En los teoremas de cierre se añaden Lean.ofReduceBool y Lean.trustCompiler. Esto requiere confiar en el compilador de Lean. Los ficheros de la raíz no introducen axiomas propios ni admiten lemas sin prueba. Las hipótesis matemáticas se verifican leyendo el tipo de cada teorema, no solo el resultado de #print axioms.

## Controles independientes

El fichero control16.py verifica que las 23.380 filas exportadas desde Lean coincidan con los CSV de la etapa previa. Comprueba las multiplicidades, las dos clases especiales, las 2.029 comprobaciones locales agrupadas y la partición de las ternas. El guion verificar_lean.sh ejecuta este control automáticamente.

Se puede reproducir la generación de la tabla y los planes con `bash regenerar.sh`. Esta comprobación adicional requiere SymPy. Los generadores proponen datos que Lean comprueba. No se necesitan para verificar las pruebas ya incluidas.

En contraste se documenta una proyección rectangular independiente para b = 6 y 12, con sus fuentes y resultados. El programa sirve de contraste externo. No interviene en la prueba de Lean. En previo quedan los cálculos y las notas de las etapas anteriores, con sus hipótesis históricas. Las fuentes de la raíz bastan para la prueba actual. El PDF se obtiene con dos pasadas de XeLaTeX sobre Corte850.tex.

## Cierre con un solo corte

El teorema frontier850 supone HeightsInputs850 y Corte216Solo. Obliga a tomar b = 18 o 24, 4b < d < 216+u(b+2), d coprimo con seis, u impar entre 3 y 255 y 8b < w < 216. Hay 115.316 ternas con b = 18 y 147.066 con b = 24 en la proyección a (b,d,u).

El directorio frontera contiene la exploración externa de estas 262.382 ternas. Frontera.cpp conserva los casos cortos cuando d > bu y trabaja con b sin reducir, ya que el máximo común divisor de b y d es uno. Los únicos grupos que llegaron al final tuvieron u = 129 y nueve valores de (b,d). Ningún caso alcanzó el umbral de interrupción de 20.000 estados. Exportar.cpp vuelve a calcular las 46 clases de esos grupos. Cerrar.cpp propone los primos para descartarlas. En ese directorio se puede ejecutar `bash reproducir.sh` con g++ y C++17.

El lema excluye46_16 de Remate16.lean demuestra que una solución bajo HeightsInputs850 no puede estar en la tabla de 46 filas. Este certificado usa tres primos y 17 grupos. El teorema conUnCorte16 de Alternativa16.lean requiere CoberturaFrontera16. El teorema coberturaFrontera850 en Corte850.lean satisface esta premisa con los 31 bloques adicionales. El resultado de C++ no se importa como premisa.

En la última región, 6 ∣ b y b ∈ {18,24}, así que d es coprimo con b. En la prueba local y en el índice J se utilizan los exponentes originales b y d. Para reutilizar el filtro aritmético, mock17 solo controla si se permiten las tres separaciones cortas. Toma el valor 12 cuando bu < d y el valor b en otro caso. La validez formal de esta elección está en punto17 y run17_sound. El fichero regiones.txt da los extremos impares de los nuevos intervalos. control17.py verifica el recuento y los datos de las dos últimas ramas.

Los archivos independientes .lean que acompañan al paquete son puntos de entrada para lectura. Para compilar se necesitan los módulos incluidos en el ZIP.

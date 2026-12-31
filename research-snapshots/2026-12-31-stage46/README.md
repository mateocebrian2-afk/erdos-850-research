# Erdős #850 — Etapa 46: restricción diádica y congruencias simultáneas normalizadas
31 de diciembre de 2026. Continuación directa de la etapa 45 y de las hipótesis descendentes de las etapas 23–44 del repositorio. Resultado parcial, condicionado a las reducciones anteriores y a la validación íntegra de los descartes computacionales. No se afirma la solución del problema.

## 1. Estado de la criba
Se parte de las 2.478 hojas de `INPUT_FRONTIER45.csv`, cada una con período 8.648.640. Las 16 clases raíz de período 60.480 se mantienen como posibles raíces. Se completaron 2.424 hojas mediante reutilización exacta de estados y máscaras; una hoja LIMIT inicial se resolvió mediante un segundo barrido de 57.983.432 pares de residuos completos del padre. Resultado final a esta fecha:

| u | Hojas excluidas nuevas | WITNESS | LIMIT | Aún no barridas por completo |
|---|---:|---:|---:|---:|
| 5 | 1.194 | 25 | 1 | 26 |
| 7 | 1.179 | 25 | 0 | 28 |
| Total | 2.373 | 50 | 1 | 54 |

Quedan **105 hojas** (`FRONTERA46.csv`): 50 testigos modulares, una hoja que excedió el tope de ejecución y 54 sin barrido completo. Los 50 testigos se comprobaron de nuevo mediante exponenciación modular directa (`witness.log`) y satisfacen la nueva restricción de q. La ejecución de ciertos padres de alta multiplicidad se interrumpió antes de materializar más estados para evitar agotar memoria; no se clasificaron como exclusión las hojas sin salida. La auditoría `summary46.py` conserva cada una de ellas. El alcance del descarte es relativo a las hipótesis de la rama y a la corrección del código exacto, no una prueba formal completa de su cobertura matemática en Lean.

Las 50 hojas con testigo tienen `13|A`. Las restantes pendientes que no contienen el 13 tienen `332640|A`. Como `A=gcd(B,M)` divide B, tenemos la siguiente nueva restricción condicional: **65520|B o 332640|B**, donde `B=b/gcd(b,d)`. No se puede afirmar todavía `13|B` en todas las soluciones hipotéticas, debido a las hojas aún pendientes.

## 2. Cómo se aceleró la criba y cómo se incorporó q
Para un representante proyectivo `(R,S)` y los residuos `(J,E)`, las ecuaciones anteriores dan `bS≡dR`, `J+Sa≡Rc` módulo el período. Si un primo auxiliar l divide J, un argumento de Bézout prueba que divide el verdadero determinante `Δ=bc−ad`. De `2Δ | q−1` (Descenso23) sigue `q≡1 (mod l)`, por lo tanto `X=2^a p^b≡2` e `Y=2^c p^d≡3^t−1`. Cuando además `l−1` divide el período, la condición local se especializa a

`(3^(E+u)−1)^R ≡ 2^(J+S) (mod l)`, y `3^(E+u)−1` no es cero módulo l.

Este test extiende a los primos auxiliares admisibles el antiguo filtro que se aplicaba solo a 5 y 7. Los lemas `detMultiple`, `qAtOne` se compilaron en Lean. No eliminaron por sí mismos todas las clases, pero se usaron en las nuevas ejecuciones.

La aceleración decisiva utiliza las identidades de la etapa 45 para transportar J entre representante padre e hijo. Para cada primo auxiliar se precomputa una máscara exacta de los k² dígitos de J y E admisibles; se obtiene por intersección la lista de dígitos que pueden sobrevivir conjuntamente. Se reutilizan las máscaras cuando las parejas de residuos coinciden módulo l−1. Se comprueban después los demás primos. Una lista incompleta nunca autoriza declarar que no existe un testigo. Los estados no procesados permanecen abiertos; no se interpretan como soluciones.

## 3. Nueva restricción uniforme sobre a: exclusión de 11 y 13
La etapa 45 exige `5040|B`. Puesto que `gcd(a,b)=1`, `B|b` y `a≥5`, todo a hipotético es igual a 11, igual a 13, o al menos 17. En efecto, cada entero de 5 a 10, y 12,14,15,16, divide 5040. El lema `aThree` comprueba esta disyunción en Lean.

Si a es 11 o 13 y l−1 divide el período, el determinante proyectado exige, **para la clase A**, `J+Sa≡0 (mod A)`; no basta con la coprimalidad genérica de J. Además, dado que 16|B y p es impar, `p^b≡1 (mod 64)`. Con c suficientemente grande (por `Descenso23.cmin`), las ecuaciones implican:

- a=11: `3^E 2049^u ≡1 (mod 2^17)`; `E≡11776 (u=5)` o `23040 (u=7) mod 32768`.
- a=13: `3^E 8193^u ≡1 (mod 2^19)`; `E≡47104 (u=5)` o `92160 (u=7) mod 131072`.

Las tablas de logaritmos modulares se comprobaron exhaustivamente en Lean, además de los períodos de 3 y el paso por congruencia de potencia. Se reducen las condiciones a cualquier divisor del período de trabajo. Para cada hoja aún no descartada, los casos a=11 y a=13 se separaron: si a divide A, es imposible por coprimalidad; si no divide A, se efectuó una búsqueda local exacta con las condiciones anteriores. **Los 90 casos examinados quedan excluidos en tres ejecuciones**, incluyendo una versión de exponenciación directa sin el filtro del determinante y con el período reducido a 4.324.320. El conjunto requerido para la frontera final (89 casos; uno quedó descartado por el reintento general) es subconjunto de las 90 exclusiones. Esto incluye las hojas generales aún pendientes; sus subcasos a=11/13 se examinaron aunque no se hubiera completado el barrido para a arbitrario.

Por las reducciones anteriores, el resultado propuesto para **toda la familia descendente que queda de u=5,7** es:

`a ≥ 17` y `32768 | (t−u)`.

La segunda implicación usa `2^(a−2)|(t−u)`, ya demostrado en `Baja23.basic`; el nuevo lema `highA` verifica el paso. La primera implica una poda fuerte cuando se refinen los períodos por potencias de dos: hasta 2^15, E no admite nuevos dígitos libres. La eliminación de a=11,13 no depende de la búsqueda general de las últimas 55 hojas; sí depende, como el resto, de la cobertura anterior y la corrección de los certificados locales.

## 4. Nuevas congruencias exactas normalizadas en p y q
Definimos `T=t−u`, `g=gcd(b,d)`, `B=b/g`, `D=d/g`, `J=Bc−Da>0`. Por las ecuaciones y los exponentes exactos,

`Y+1=3^T(1+X)^u` y `Y^B=2^J X^D`, siendo `X=2^a p^b` e `Y=2^c p^d`.

### Lado p
La etapa 23 ya daba `p^(b−d) | 2^c − (3^T−1)/p^d`. Escribimos `Qp=(3^T−1)/p^d`, entero por el resultado previo. Expandiendo al segundo orden en X se obtiene una forma normalizada más precisa:

`2^c − Qp = p^(b−d) [u·2^a + p^d W]` para algún entero W.

En particular `ν_p(2^c−Qp)=b−d`, pues `p>10^8` y `u=5,7`. Equivalente a que el cociente `(2^c−Qp)/p^(b−d)` es congruente con `u 2^a` módulo `p^d`, no solamente una unidad módulo p. Se formalizaron `powPlusFirst`, `pNormalized` y la transferencia de unidad `unitAfterNormalize` en Lean. Este enunciado explícito puede incorporarse como prueba adicional cuando se reconstruya una pendiente.

### Lado q
B es par y D impar. Como `Y=3^t q^u−1`, se deduce `2^J(1−3q)^D ≡ −1 (mod q^u)`. En particular `Qq=(2^J+1)/q` es entero. La expansión de la potencia y su inversa a dos órdenes da:

`Qq ≡ −3D (mod q)` y

`2 Qq + 6D + 9D(D+1)q ≡ 0 (mod q²)`.

Puesto que `q>p^b` y `D<B<10^12`, se cumple `0<3D<q`; por tanto `D = ((−Qq) mod q)/3`. Esto recupera D sin ambigüedad a partir de un dígito q-ádico normalizado. Se verificaron `qFirst`, `powPlusSecond`, `qSecond`, `qRecover` en Lean. Los dos teoremas de normalización son implicaciones algebraicas exactas; su conexión con el caso descendente usa las identidades y divisibilidades explícitas arriba, no supone haber demostrado la inexistencia de soluciones. No hay conclusión de cierre a partir de estas congruencias por sí solas.

## 5. Formalización y reproducción
Se compilaron cinco módulos autónomos con Lean 4.24.0, sin `sorry` ni nuevos axiomas: `PQLifts46.lean`, `Dyadic46.lean`, `SmallACertificate46.lean`, `SmallAPath46.lean` y `CoverageSmall46.lean` (31 teoremas comprobados, informes `#print axioms` adjuntos). Incluyen pruebas de las identidades, conexiones diádicas y comprobaciones nativas de tablas finitas. `SmallACertificate46.lean` implementa un certificado separado de las 90 exclusiones con un plan de 58 primos y una órbita multiplicativa exacta; compiló con éxito, incluido `allExcluded`, que verifica las 90 exclusiones y la tabla cíclica de generadores. `SmallAPath46.lean` verifica la validez del plan y la completitud de la enumeración de dígitos, y `CoverageSmall46.lean` comprueba que las 90 exclusiones cubren todos los casos pertinentes de la frontera actual. Esto no debe confundirse con una formalización completa de la conexión del algoritmo con todas las hipótesis de etapas 23–45. El generador de la órbita se comprueba por enumeración de todas las unidades del cuerpo finito; la identidad `X=2^a p^b` y `A|B|b` justifica limitar x a esa órbita. Las 90 exclusiones fueron reproducidas además mediante búsqueda local directa independiente (`small_direct.csv`).

Para reproducir el código C++ se incluyen copias de las fuentes de etapa 45 importadas por estos ficheros. Disposición: `ETAPA46/` y `stage45/` como directorios hermanos. Compilar con `g++ -O3 -std=c++17`. Las salidas `mask_*.csv` proceden de `mask46.cpp` con `100000000 10000000` en tareas 0–3, `150000000 15000000` en tareas 4–9 y `250000000 30000000` en tareas 10–15. `exception.csv` usa `250000000 80000000`. Se interrumpieron los padres grandes antes de completar las hojas no registradas. El barrido reordenado alternativo produjo 24 testigos y 2.454 límites, no se usa como certificado de exclusión. Las salidas `small_[0-3].csv` usan `smallA46.cpp` con tope 2.000.000; `small_nodet.csv` y `small_direct.csv` son verificaciones sin el filtro del determinante (la segunda por potencias directas y prefijo 10). `summary46.py` audita que las 90 exclusiones cubren todos los casos pertinentes de la frontera restante. `witness.log` verifica 50 testigos.

## Próximo objetivo
Introducir 2^15 como factor de los períodos de criba, usando `32768|T` para que E no crezca libremente durante los levantamientos diádicos. Completar en paralelo las 55 hojas aún no resueltas mediante transmisión por bloques de estados en vez de materializar cientos de millones de pares en memoria. Después utilizar las dos congruencias normalizadas en p y q sobre las pendientes concretas. Sigue pendiente tanto el cierre exhaustivo de u=5,7 como el problema general #850. No se ha modificado GitHub ni enviado esta etapa a revisión externa.

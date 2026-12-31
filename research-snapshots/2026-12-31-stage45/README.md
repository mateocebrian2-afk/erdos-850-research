# Erdős #850 — Etapa 45: criba proyectiva, reutilización de residuos y frontera reducida
31 de diciembre de 2026. Continuación de la etapa 44, PR [#142](https://github.com/mateocebrian2-afk/erdos-850-research/pull/142), commit `f7b3e9b896e6d7fe5e01bc630af67ea72e5e0b5a`. Investigación asistida por IA. **Resultado parcial; no constituye una solución de #850.**

## Hipótesis y alcance
Se mantienen las ecuaciones y restricciones de la rama descendente de las etapas 23–44: `2^a p^b+1=3q`, `2^c p^d+1=3^t q^u`, `d<b`, `u∈{5,7}`, `p,q≥10^8`, pares de exponentes primitivos, `8|(t-u)`, `gcd(t-u,u)=1`, y las reducciones de bits y del determinante de Baja23/Proyectiva60. Escribimos `g=gcd(b,d)`, `B=b/g`, `D=d/g`. La hipótesis de cota `B<10^12` se hereda de la etapa 43 (especialización ponderada de Matveev explícita). Las cuatro exclusiones CAP dependen de esa cota. No se ha certificado aquí de nuevo la validez analítica de esa especialización.

## Resultado computacional principal
La frontera inicial se ha reproducido **completa**, no solo una muestra. Para `u=5`, 11.885 de 13.824 clases quedan eliminadas; para `u=7`, 12.227 de 13.824. Coinciden exactamente los recuentos de `Datos60.lean`. Las 3.536 clases iniciales supervivientes fueron refinadas por 11. Después de resolver los límites de ese primer cálculo mediante reutilización de residuos, se obtuvieron 41.889 exclusiones y 543 testigos modulares en las 42.432 clases hijas, sin pendientes de ejecución en ese nivel. Se comprobaron independientemente los 543 testigos mediante la ecuación local, usando exponenciación modular directa.

| Etapa | Período | Hijas evaluadas | Exclusiones aritméticas | LIMIT | WITNESS |
|---|---:|---:|---:|---:|---:|
| Refinamiento 11 | 665.280 | 42.432 | 41.889 | 0 | 543 |
| Refinamiento 13 de las 543 | 8.648.640 | 7.602 | 5.048 | 2.461 | 93 |
| Refinamiento adaptativo de 76 nodos WITNESS completos (17 seleccionado) | 147.026.880 | 1.368 | 1.351 | 0 | 17 |
| Refinamiento adaptativo de los 17 (19 seleccionado) | 2.793.510.720 | 340 | 328 | 0 | 12 |
| Refinamientos 23,29,31 de los 12 | hasta 57.761.421.157.440 | 746 | 727 | 0 | 15 intermedios, ninguno terminal |

La última fila incluye aparte **4 exclusiones por cota CAP** y cuenta nodos internos que posteriormente se refinan. Los 15 testigos intermedios no son hojas pendientes. No se descarta ninguna fila LIMIT ni se confunde un testigo modular con una solución entera. Se comprobaron otros 110 testigos de las etapas 13 y 17 de forma independiente.

El árbol de cobertura deja **16 combinaciones raíz**, 8 para cada u, de las 3.536 iniciales (3.520 eliminadas, 99,55%). El fichero `FRONTERA_PENDIENTE.csv` contiene las 2.478 hojas pendientes: 2.461 por límites de cómputo y 17 con testigos modulares. No son 2.478 pendientes racionales reconstruidas, sino clases proyectivas de período 8.648.640. No se ha alcanzado aún el umbral `M>2·10^24` para esas clases.

Los valores de `A=gcd(B,60480)` restantes son 10080, 15120, 20160, 30240, 60480. Las etiquetas z son las mismas ocho para cada u:

| A | z |
|---:|:---|
| 10080 | 1, 5 |
| 15120 | 1, 3 |
| 20160 | 1, 2 |
| 30240 | 1 |
| 60480 | 0 |

Por consiguiente, condicionado a las reducciones anteriores y a la validación de los certificados de las exclusiones:

`10080 | B` o `15120 | B`. En particular `5040 | B`, y por primitividad de B,D, `gcd(D,5040)=1`. Esta última implicación y el fuerte agrupamiento de las hojas pueden ser útiles para el siguiente ataque simultáneo en p y q. No se debe presentar la lista raíz como todas las soluciones, ni el lema condicional como una prueba general.

## Dos mejoras exactas al algoritmo

### Reutilización de J,E entre refinamientos
Si el representante anterior `(R,S)` es primitivo, escogemos x,y con `xR+yS=1`. Para el nuevo representante `(R',S')` que reduce a la misma clase proyectiva módulo m, escribimos `R'S-S'R=mK`. Sea `λ=xR'+yS'`. Entonces

`R' = λR + myK`, `S' = λS − mxK`.

En consecuencia, el determinante `J=Rc-Sa` cambia por `J'≡λJ (mod m)`, y `E=t-u` no cambia. Como los representantes son primitivos, λ es una unidad módulo m. Solo se transportan los pares `(J,E)` que sobreviven en el padre y se prueban los nuevos dígitos, en vez de recalcular el árbol desde cero por cada hijo. Si la lista del padre fue truncada, no se permite declarar una exclusión por falta de testigo. `Lift45.lean` comprueba la identidad de transporte y el congruente en enteros.

### Prueba local mediante una sola clase de logaritmos discretos en un grupo finito
Para una raíz primitiva de F_l, sea i el logaritmo del residuo x, w el logaritmo de 2^J y y el logaritmo del residuo no nulo `3^E(x+1)^u-1`. Si L=l−1, la ecuación local exige `Ry≡w+Si (mod L)`. Con G=gcd(R,L), necesariamente `Si+w≡0 (mod G)`. Puesto que gcd(R,S)=1, S es invertible módulo G. Basta comprobar los i de la única clase `i≡−w S^{-1} (mod G)`. El programa usa una tabla de potencias exacta y verifica que el generador recorre todo el grupo; no se usan aproximaciones. Se verifican en Lean las identidades de la restricción y de su inversión. El objetivo es que un recorrido más rápido permita distinguir mejor límites computacionales de verdaderos descartes.

## Comprobación especial: A=1890
Las 16 etiquetas impares de A=1890 para cada u se trataron de forma independiente, sin los filtros de bits ni del determinante más antiguos. Tras el refinamiento por 11 y tres primos auxiliares adicionales (47521,55441,66529, cuyas órdenes dividen el período), quedan tres clases para u=5 y ninguna para u=7. Las 42 hijas de las tres clases finales por 13 quedan descartadas. Los dos programas C++ (exponenciación directa y recorrido por la clase de logaritmos) coincidieron en **todos** estos resultados. Un tercer comprobador Python/NumPy, por búsqueda en anchura y exponenciación directa, corroboró las 24 clases hijas de los dos testigos publicados en etapa 44.

## Estado de Lean y límites
Con Lean 4.24.0 se compilaron `Lift45.lean` (5 lemas algebraicos), `Coverage45.lean` (4 comprobaciones de cobertura combinatoria para A=1890) y `Residues45.lean` (2 lemas de divisibilidad y poda por cota). Sus informes `#print axioms` están adjuntos; sin `sorry` ni nuevos axiomas. Las comprobaciones nativas de cobertura usan `Lean.ofReduceBool` y `Lean.trustCompiler`. No se debe afirmar que Lean ha comprobado la validez de **todos** los descartes computacionales. `Certificates45.lean` contiene enunciados ejecutables ligados al `Sieve44` original para la subfamilia A=1890; requiere el entorno Mathlib y las dependencias de etapas anteriores, y queda sin compilar. `Sieve45Standalone.lean` es el ensayo autónomo de 24 comprobaciones con las definiciones originales extraídas de Sieve44; la ejecución se interrumpió antes de completar por tiempo. Los descartes se realizaron en C++ con aritmética exacta. La auditoría `frontier45.py` comprueba que las hojas de cada refinamiento registrado son exactamente todas las hijas de la clase padre, sin convertir un límite en una exclusión.

## Reproducción
Ficheros de entrada y salida se incluyen. Dentro de esta carpeta, compilar cada programa con `g++ -O3 -std=c++17`. `sieve45.cpp` contiene la criba rápida; `sieve45_direct2.cpp` la variante directa. Para replicar el primer barrido: `./sieve45_fast 300000 <u> <Amin> <Amax> 1 0` (rangos 6–20, 21–60, 61–200, 201–60480), luego `./sieve45_fast 300000 0 0 60480 1 0 11 < taskN.txt`. Los archivos `reuse*.csv`, `retry*.csv` proceden de `reuse45.cpp` con límites 2.000.000 y 12.000.000, respectivamente. `round11_final.csv` fusiona solo filas LIMIT que fueron resueltas en los reintentos. `adapt45.cpp` procesa `adapttaskN.txt` con argumentos 12000000 3000000. `deep45.cpp`, `deep2_45.cpp`, `tail45.cpp` procesan sus respectivos ficheros de tareas por stdin. Los archivos `witness*.log` corresponden al verificador de exponenciación directa. `python3 summary45.py` y `python3 frontier45.py` verifican cobertura de las salidas y regeneran la frontera. Ejecutar `python3 verify45.py` (NumPy) para la verificación independiente de las 24 clases particulares. Para las formalizaciones autónomas: `lean Lift45.lean`, `lean Coverage45.lean`, `lean Residues45.lean`.

## Próximo objetivo
Las únicas ocho clases raíz por cada u concentran los límites de cómputo. El problema ahora es la multiplicidad de estados `(J,E)` en esas clases, no la cantidad de clases iniciales. Conviene explotar la nueva condición `10080|B o 15120|B` y las divisibilidades simultáneas modulo p^d y q^u para podar estados antes de introducir otros factores primos, y/o representar J,E como conjuntos CRT comprimidos. Hay que completar esas ramas y certificar los descartes en Lean antes de afirmar el cierre de u=5,7. No se ha alterado GitHub ni enviado esta etapa a revisión externa.

# Erdős 850 · residuo exacto y cota aritmética para u=15 (etapa 29)

Continuación de Techo11_850. **No se ha resuelto u=15.** La reducción incondicional anterior de la orientación d<b, `Cubic850.cinco850`, sigue dejando u∈{3,5,7,9,15}. Esta etapa incorpora un método considerablemente más preciso de valoración de los menores.

## Resultado formal

Con los cinco bloques de tamaños (3n,6n,7n,6n,3n), K=5n≥30000, cuatro columnas l=0,1,2,3 y altura J=gridHeight 5 K 4, se obtiene un mismo determinante normalizado D≠0 tal que

    v_3(|D|) ≥ 0.152 K²
    v_5(|D|) ≥ 0.170 K².

Junto con la valoración binaria de la etapa 25 (21.81 K² log 2), queda

    log |D| ≥ 22.44 K² log 2.

Esto es un teorema, no un cálculo experimental. `Cubic850.N29.preparedFour15` aplica la cota directamente a cualquier supuesta solución de Baja23 con u=15; no requiere una hipótesis analítica nueva. Falta un techo superior menor que esta cota, o cambiar la geometría.

## Mecanismo

Para nodos enteros distintos a_i, la identidad de Vandermonde en la base binomial da

    (∏ i!) det[choose(a_j,i)] = Vandermonde(a).

En una clase de residuos p de población n_r, la diferencia de dos nodos es p veces la diferencia de sus cocientes. Por tanto

    2 v_p(V) ≥ Σ_r [n_r(n_r−1) + 2 Σ_{j<n_r} v_p(j!)].

La desigualdad se aplica por separado a cada bloque y a cada máscara no nula en la expansión de Laplace. La normalización por las potencias mínimas de B y −3 conserva esta divisibilidad y permite añadir la valoración exacta de cada monomio residual; el mismo entero D sirve simultáneamente para todos los primos.

Para tres clases y W filas, si x_k,y_k,z_k son las poblaciones de cada clase, S_k=x_k+y_k+z_k y C_0=Σx_k, el refinamiento probado es

    Σ_k (x_k²+y_k²+z_k²)
      ≥ (Σ_k S_k²)/3 + [3/(2W)](C_0−N/3)².

Con cuatro columnas, la clase 0 contiene las columnas 0 y 3; las clases 1 y 2 contienen una columna cada una. La inyectividad del menor implica C_0≥N−2J. El término cuadrático de desequilibrio no se pierde al normalizar.

## Módulos nuevos (Lean 4.24.0, Mathlib v4.24.0)

- VandInt29: identidad exacta y producto de Vandermonde para cada máscara.
- Val29: suma de valoraciones de pares, factoriales y escalamiento por p.
- Residuo29: partición de nodos en clases de residuos con poblaciones arbitrarias.
- Normal29: valoración de máscaras y normalización simultánea, incluido el monomio.
- Cuadrados29: Legendre truncado a profundidad arbitraria y desigualdad cuadrática de tres clases.
- Tabla29: identidad de poblaciones por filas y columnas; cotas del premio aritmético.
- Aplicacion29: capacidad de la retícula, Cauchy para cualquier número de residuos y transferencia de una cota real a la valoración entera.
- Cuatro29: cotas 0.152 K² y 0.17 K² para el mismo D.
- Cota29: cota 22.44 K² log 2 y aplicación incondicional a Baja23 u=15.
- VariableGrid29: rango completo de retículas con alturas y desplazamientos independientes, sin fijar el número de bloques ni sus tamaños. Es suficiente que Σ_l(J_l−W+1)≥Σ_k S_k, con J_l≥W y nodos distintos.

Comprobados localmente todos los módulos con Lean. Los nuevos teoremas de valoración y cota aritmética dependen de propext, Classical.choice, Quot.sound. La aplicación a Baja23 hereda Lean.ofReduceBool y Lean.trustCompiler de las verificaciones finitas de las etapas anteriores. No se introducen axiomas propios, sorry ni admit.

## Exploración numérica (NO es una prueba)

Para comparar geometrías se usan límites continuos normalizados por K² log 2. La brecha se define como techo menos suelo; una brecha negativa orienta la siguiente certificación. Los datos no son las cotas finitas del teorema fourArithmetic: corresponden a perfiles y normalizaciones variables.

- Etapa 28, cinco filas, cuatro columnas, 48 momentos: brecha ≈0.366435.
- Cinco filas con altura variable y pérdida por residuos: brecha ≈0.108588.
- Cinco filas con acoplamiento del monomio residual 3 y de las valoraciones: brecha ≈0.091074.
- Optimización adaptativa de cinco filas en el extremo θ=t log 3/log q=1: brecha ≈0.017207.
- Seis filas, cuatro columnas y θ=1: brecha ≈−0.057919, configuración R≈9.887392, α=(0.53735631,1.09773506,1.36490863,1.36490863,1.09773506,0.53735631), alturas=(1.33904938,1.66095062,1.66095062,1.33904938), desplazamientos=(−0.14631454,−0.03335464,0.03335464,0.14631454). Suelo continuo ≈33.00372364; techo continuo ≈32.94580481.

El extremo θ=1 no es admisible exactamente (Baja23 da θ<1), pero su margen sugiere un intervalo próximo por continuidad. Se necesitan certificados racionales, control de retícula finita, generalización de la valoración binaria a seis filas y formalización completa de la envolvente para descartar soluciones. Con seis grupos se observan también brechas ≈−0.033015 en θ=0.75 y ≈0.001913 en θ=0.5. Con siete grupos aparecen brechas ≈−0.177581 (θ=1), −0.130913 (θ=0.75), −0.082235 (θ=0.5) y +0.014220 (θ=0). Son evaluaciones puntuales, no un certificado para los intervalos intermedios. El lema variable_independent ya demuestra el rango para las nuevas alturas desiguales; quedan por certificar la valoración binaria en la geometría elegida, el transporte y el techo de momentos, junto con el control de redondeos. Las exploraciones están en momentos29. No representan una prueba del cierre.

## Reproducción

    sha256sum --quiet -c SHA256SUMS
    lake update
    lake exe cache get
    JOBS=2 lake env bash verificar29.sh

Si ya se han compilado las etapas anteriores hasta 28, usar `lake env bash verificar29.sh solo29`. También se incluyen los registros de compilación de cada módulo nuevo. Los scripts NumPy/SciPy sirven exclusivamente para explorar diseños y no intervienen en los teoremas de Lean.

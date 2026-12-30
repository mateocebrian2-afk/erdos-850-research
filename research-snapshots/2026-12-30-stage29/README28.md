# Erdős 850 · certificación en Lean de la envolvente para u=11

Continuación directa de Cinco850. Se retoman las 40 franjas racionales y los diez momentos de Chebyshev. No se modifica la orientación del problema: esta reducción es para la rama d<b.

## Resultado incondicional en Lean

**Cubic850.cinco850:** si una tupla pertenece a Family850 y d<b, entonces u∈[3,5,7,9,15]. **Cubic850.once850** excluye u=11 en Baja23. El teorema **Cubic850.Momentos26.Cert11.techo11** demuestra la cota superior sin hipótesis analíticas adicionales. Los tres se compilaron con éxito.

## Nueva estimación

Con K=5n≥30000, D=1.667, las abscisas son -1,0,1. La ordenada normalizada es (m−(J−1)/2)/K, T=t/K, y cada franja tiene extremos 253 i/20000 y 253(i+1)/20000. Definimos A=(9.202−1.584 T_lo/2)/11, F=(2 T_hi+11 D)/4.

Para cada grupo k (tamaños relativos α=(0.6,1.2,1.4,1.2,0.6)), se usa el perfil

    (k−2)(1.585 y−A x) + s_k + Σ_{d=1}^{10} λ_{k,d} T_d((T x+11 y)/(2F))

y su máximo no negativo para los dos extremos de T. Los coeficientes s y λ se mantienen exactamente como los racionales de la etapa 27. Los polinomios T_d son los de Chebyshev.

Se prueban |T'_d|≤d², |T''_d|≤d⁴ para d≤10 en [-1,1]. Si f+C x²/2 es convexa y C≥0, la envolvente es semiconvexa. Reflection permite tanto la regla compuesta del trapecio superior como la cota inferior de puntos medios:

    ∫_a^b f ≤ (b−a)[(f(a)+f(b))/2 + C(b−a)²/8]
    (b−a) f((a+b)/2) ≤ ∫_a^b f + C(b−a)³/8

Esto evita imponer una cota Lipschitz para toda la retícula. Basta utilizar 256 celdas, y corregir por el ancho de la franja de T y por K≥30000. Los costes logarítmicos factoriales se verifican usando F/α elevado a 1000 y comparado con 2^p; no se confía en un logaritmo aproximado. El verificador independiente Python tiene máximo exacto estrictamente inferior a 24.36 (aproximación impresa: 24.34749726168053).

La cota inferior formal anterior es 24.37 K² log 2. Cualquier certificado válido de la tabla da una contradicción. El margen para la nueva cota explícita 24.36 es 0.01 K² log 2.

## Módulos

- Cheb28: continuidad, diferenciabilidad y cotas de Chebyshev.
- Cuadratura28, Malla28: convexificación, reflexión y cuadratura rigurosa.
- Envolvente28, ScoreFin28: máximo no negativo de perfiles semiconvexos.
- Datos11_28, Calculo11_28: datos racionales y cálculo finito de los costes.
- Perfil11_28, Slab11_28: interpretación real, control de T y malla de ordenadas.
- Coste11_28, Transporte11_28: términos factoriales, transporte y suma en el retículo.
- DualFin28, Asignacion11_28: desigualdad dual normalizada con los diez momentos.
- Parametros11_28: cobertura de las 40 franjas y estimación factorial global.
- Techo11_28: demuestra Techo11 desde las desigualdades racionales de Checks11.
- Check11_28 y Cierre11_28: validación nativa del cálculo finito y cierre de la contradicción para u=11.

Los módulos incluidos en orden28.txt son exactamente los compilados con Lean 4.24.0, Mathlib v4.24.0, con sus registros. Para los lemas analíticos, #print axioms devuelve propext, Classical.choice, Quot.sound. El cálculo finito usa native_decide, cuya confianza incluye Lean.ofReduceBool y Lean.trustCompiler.

## u=15

La exploración numérica (no una demostración) de un perfil de cinco grupos y anchura H=4, R≈8.44399389, desplazamiento≈0.07880139, α≈(0.70329514,1.15078099,1.29184774,1.15078099,0.70329514) da una cota inferior exploratoria ≈22.02986914 y techo exploratorio ≈22.39630432 con 48 momentos: brecha ≈0.36643517. Con seis momentos la brecha era ≈0.39034175. También se ensayaron columnas no consecutivas, sin obtener contradicción. Aumentar momentos solos parece saturar; conviene mejorar la valoración prima o cambiar la geometría del determinante. No se ha excluido u=15.

## Reproducción

    sha256sum --quiet -c SHA256SUMS
    lake update
    lake exe cache get
    JOBS=2 lake env bash verificar28.sh

Para usar objetos ya construidos de la etapa 27: lake env bash verificar28.sh solo28.

El certificado independiente se comprueba por:

    python3 momentos28/check28.py

El script usa solo Fraction y aritmética entera para las decisiones; la salida decimal es únicamente informativa. Los scripts de exploración de u=15 sí recurren a SciPy/NumPy y solo sirven para proponer geometrías; no forman parte de la prueba.

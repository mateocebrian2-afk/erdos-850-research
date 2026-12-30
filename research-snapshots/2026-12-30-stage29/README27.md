# Erdős 850 · diez momentos y conservación de la divisibilidad por 3

Esta entrega continúa Seis850. README26.md documenta el estado previo. Cinco850.md y Cinco850.pdf contienen la demostración escrita y las instrucciones matemáticas para interpretar el certificado racional.

## Resultados

- Normal27: normalizedDiv conserva la divisibilidad prima de la interpolación tras extraer los monomios comunes, incluso para el primo 3.
- Primos27, CotasPrimas27, ValuacionesDoble27, Tres15_27: nuevas cotas inferiores verificadas en Lean (24,37 para u=11 con H=3; 25,31 para u=15 con H=2; 22,88 para u=15 con H=3).
- Copla27: acoplamiento u log q + (t+u) log 3 / 2 ≤ c log 2.
- Energia27, Vandermonde27, Binomial27, Bloques27, CotaGeneral27: estimación para cualquier número finito de momentos.
- Dual27: envolvente dual conjunta para transporte y momentos.
- Once27: Techo11 es la cota superior pendiente de formalizar en Lean; once_condicional demuestra la contradicción suponiéndola.
- Quince27: preparación no condicional de la cota inferior 25,31 para u=15, H=2.
- Cinco850: reducción global a {3,5,7,9,15} bajo Techo11, y balance formal de la criba en esa eventual etapa (9 609 combinaciones).

**Prueba escrita de u=11:** El certificado racional externo da <24,341 para la misma expresión con cota inferior 24,37. El código de comprobación usa solo enteros y Fraction; no usa resultados de optimización flotante para aceptar ninguna desigualdad. Todavía no se ha verificado íntegramente esa cuadratura en Lean. No se afirma que cinco_condicional sea un teorema incondicional en Lean.

Para u=15, las cotas superiores escritas son <26,673 (H=2) y <23,699 (H=3). Las cotas inferiores de ambos anchos no se pueden intercambiar. El caso sigue abierto, al igual que la orientación inversa.

## Reproducción

Se prueban los módulos nuevos con Lean 4.24.0 y Mathlib v4.24.0 sobre los módulos de las etapas anteriores. Uso desde este directorio:

    sha256sum --quiet -c SHA256SUMS
    lake update
    lake exe cache get
    JOBS=2 lake env bash verificar27.sh

Si ya se dispone de los objetos de la etapa anterior, ejecutar JOBS=2 lake env bash verificar27.sh solo27.

Para comprobar los certificados de forma independiente de Lean, ejecutar Python 3 sin optimización:

    python3 momentos27/cert11.py
    python3 momentos27/cert15.py
    python3 momentos27/cert15H3.py

No requieren paquetes externos en modo de verificación. Opcionalmente el argumento --generate propone un JSON nuevo usando NumPy y SciPy; no es necesario para verificar los JSON suministrados. Los resultados decimales impresos son aproximaciones; la comparación de todos los límites se hace con racionales exactos. La nota explica cómo los límites de derivadas y la corrección del trapecio garantizan cobertura continua del dominio, no solo el muestreo.

Los registros de #print axioms están en logs. Los nuevos teoremas analíticos y de valuaciones dependen únicamente de propext, Classical.choice, Quot.sound. Los resultados globales condicionales reutilizan además Lean.ofReduceBool y Lean.trustCompiler de las evaluaciones nativas anteriores. No se añadieron postulados matemáticos ni pruebas incompletas.

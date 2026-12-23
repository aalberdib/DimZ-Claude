# Distributividad mínima: LibreP y recíproco de Dedekind (2026-12-19)

Todo vale en niveles enteros de cualquier signo; ningún resultado usa δ ≥ 0. Sin axiomas nuevos.

## Recíproco de Dedekind (probado)
- Rombo general (`Diamante P X Y Z T`): ínfimos dos a dos P, supremos dos a dos T, P ≠ T (altura
  libre). En un rombo: X, Y, Z al mismo nivel, D(X,Y,Z) = δX − δP > 0, δT = δP + 2·D.
- Construcción de Dedekind: P = (A↓B)↑(B↓C)↑(C↓A), T = (A↑B)↓(B↑C)↓(C↑A), A' = (A↓T)↑P, etc.
  Siempre δA' = δB' = δC' = δP + D y δT = δP + 2D. P ≅ T ⟺ D = 0. Si D ≠ 0, (P, A', B', C', T)
  es un rombo de altura exactamente 2D, dentro del subretículo generado por A, B, C.
- Consecuencia: un subretículo cumple la condición mínima (D = 0) ⟺ no contiene rombos.
  Global: distributivo ⟺ sin rombos. Vale en todo sistema de la opción 1 (cada Arriba L).
- Cuatro puntos de Lin K: rombo explícito (S_n, a, b, p = (a↑b)↓(c↑d), a↑b), altura 2.

## LibreP (calculado)
- m(A,B) existe ⟺ cota inferior común; entonces es el mínimo de exponentes.
- Sobre toda cota L, de cualquier nivel: D ≡ 0, sin rombos, teorema dimensional n-ario y
  Props. 107–108 para toda familia con cota común. LibreP tiene objetos de todo nivel entero.
- Sin cota común: cada ley distributiva vale en cuanto existen los ↓ que menciona.
  Ejemplo 6, 2, 3: D(6,2,3) no está definido (2 y 3 sin cota común) y la ley vale.

## Entrega
- Sección LaTeX: distrib-min/latex/seccion-distributividad.tex (reemplaza la sección
  sec.distrib de 06-reticulo.tex, conserva sus etiquetas). Compilada aparte: 5 páginas, sin
  advertencias (prueba-seccion-distributividad.pdf).
- El abierto «recíproco de Dedekind no formalizado» (11-abiertos.tex) queda cerrado.

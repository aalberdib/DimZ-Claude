# 10 · Veblen–Young en Lean: la parte geométrica (22 dic)

El teorema de Veblen–Young tiene dos mitades:

1. **Geométrica.** En un espacio proyectivo de dimensión ≥ 3 cuyas rectas tienen al menos tres
   puntos, todo plano cumple Desargues.
2. **Algebraica.** Un plano o espacio desarguesiano se coordena con un anillo de división D
   (cálculo de segmentos de Hilbert, o de von Staudt), y el espacio es el de subespacios de Dⁿ.

**La mitad 1 está probada en Lean dentro de la teoría, sin `sorry` y en todo nivel**
(`lean/HilbertIIIV/DesarguesPlano.lean`, axiomas estándar en
`lean/logs/axiomas-desargues-plano.log`). La mitad 2 sigue citada: formalizarla es construir el
anillo de división a partir de Desargues, un trabajo de otro tamaño. No se agrega ningún axioma.

## 1. Enunciados

- `desargues_plano`: π plano dentro de un espacio Ω (ventana de altura 4); triángulos PQR,
  P'Q'R' de π en perspectiva desde O, no degenerados, con lados correspondientes distintos; V un
  punto de Ω fuera de π y V' un tercer punto de la recta OV. Entonces los cortes
  (P⊔Q)⊓(P'⊔Q'), (P⊔R)⊓(P'⊔R'), (Q⊔R)⊓(Q'⊔R') están en una recta de π.
- `desargues_en_ventana`: en una ventana generada [o, Ω] de altura ≥ 4 en la que toda recta
  tiene tres puntos (`TresPuntos`), **todo plano π ≤ Ω cumple Desargues**. V sale de que la
  ventana es generada, el espacio π ⊔ V tiene altura 4 y V' sale de los tres puntos.

## 2. Idea de la prueba

Se levanta la configuración fuera del plano. Para cada par de lados se aplica Desargues espacial
(`desargues_espacial`, notas 02) a los triángulos PQV y P'Q'V', PRV y P'R'V', QRV y Q'R'V', todos
en perspectiva desde O (V' está en OV). Sale que cada corte del plano está en la recta de dos de
los puntos U₁ = (P⊔V)⊓(P'⊔V'), U₂, U₃, que están fuera de π.

- Si U₁, U₂, U₃ generan un plano τ, τ ≠ π y los tres cortes están en la recta τ ⊓ π.
- Si están alineados, los tres cortes caen en esa recta y en π, así que son un mismo punto y
  cualquier recta de π por él sirve.

Lemas de incidencia nuevos: `fuera_corta` (la recta AV corta a π solo en A), `rec_inf_planos`
(dos planos distintos de un espacio se cortan en una recta), `lado_no_centro`, `U_ne_V`,
`paso_espacial`.

## 3. La frontera, completa

Junto con las notas 08:

| Ventana-plano | Desargues |
|---|---|
| dentro de una ventana generada de altura ≥ 4 con tres puntos por recta | **siempre** (Lean) |
| sin esa ventana alrededor | puede fallar, en todo nivel (Lean + existencia clásica de planos no desarguesianos) |

Para coordenar sin agregar axiomas basta trabajar en ventanas generadas de altura ≥ 4 con tres
puntos por recta. Ahí Desargues es teorema; el anillo de coordenadas existe por la mitad 2
(citada). En `Lin K` las rectas tienen |K| + 1 ≥ 3 puntos (infinitos en ℝⁿ), así que la hipótesis se
cumple.

## 4. Lo que falta de Veblen–Young

- Construir D a partir de Desargues (suma y producto de puntos de una recta, asociatividad y
  distributividad desde Desargues) y probar que la ventana es la de subespacios de Dⁿ. Es la
  formalización grande; no está hecha.

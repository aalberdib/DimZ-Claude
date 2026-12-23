# Problema abierto 4: incidencia y orden coinciden en Klein

Fecha: 2026-12-22. Archivo Lean: `lean/NoEuclidiana/Coinciden.lean` (sin `sorry`; axiomas en
`lean/axiomas-coinciden.log`). Subsección: `latex/coinciden-subseccion.tex`; integración en
`latex/cambios-abierto4.md`.

## Enunciado

Sean a ≤ 0, π un plano sobre F_a (fondo ideal de Klein), ℓ una recta de π, P un punto de π fuera de
ℓ y m una no secante por P (recta de π por P que no corta a ℓ sobre F_a). Entonces

- m es asintótica a ℓ (incidencia, Def. `NE.D asint`, Teorema `NE.T asint`) ⟺ m es de borde en el haz de P
  (orden, Def. `OF.D borde`, Teorema `OF.T asint`);
- m es ultraparalela ⟺ m es interior;
- m siempre es asintótica o ultraparalela.

Lean: `klein_coinciden`. Además `klein_clasifica`: hay c ≠ 0 en la parte ≥ a con
ℓ ∩ m = S_a + ⟨c⟩, q(c) ≥ 0, y m es asintótica ⟺ q(c) = 0.

No hay contraejemplo: la respuesta al problema es «sí, siempre coinciden». Vale en todos los niveles
y no usa axiomas nuevos.

## Idea de la prueba

1. Reducción. Cada objeto sobre F_a es S_a más su parte ≥ a; S_a es ortogonal a la parte ≥ a y
   q ≥ 0 en S_a. Las dos rectas se cortan en S_a + ⟨c⟩ con q(c) ≥ 0. Las rectas del haz de P son
   P + ⟨x⟩ con x ∈ ℓ, y son secantes ⟺ q(x) < 0. La separación del haz es la de Lin ℚ (razón doble).
2. q(c) > 0, incidencia: la polar n = π ∩ c^⊥ es recta y corta a toda recta de π por c (proyección de
   un vector temporal). Vale desde todo punto exterior: ultraparalelas.
3. q(c) > 0, orden: con f ∈ ℓ ⊥ c temporal y s = min(1, q(c)/(−q(f))), las no secantes P+⟨c ± s f⟩
   separan a m de toda secante: interior.
4. q(c) = 0, incidencia: lema de vectores isótropos (B(c,z)=0 ⇒ q(z) ≥ 0, con igualdad solo para
   múltiplos de c). Para cada recta n de π se construye k ∋ c que no la corta (dos casos: c ∈ n o
   c ∉ n, este último con z = B(c,y)x − B(c,x)y). Ninguna polar: asintóticas.
5. q(c) = 0, orden: las secantes P + ⟨c + t'f⟩ se acercan a m; con S2/S3, ningún par de otras no
   secantes separa a m de todas ellas: borde.

## Probado y citado

- Probado en Lean: todo lo anterior.
- Citado: nada.
- Observación no formalizada: un plano puede no tener asintóticas, porque la cónica puede no tener
  puntos racionales (ej. −x0² + 3x1² + 3x2² con e1+e2+e3, e4+e5+e6). Ahí toda no secante es
  ultraparalela e interior; es coherente con el teorema.

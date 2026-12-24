import Orden.Rayos
import OrdenFinal.Finitud

/-!
# Axiomas de Orden, Parte II (corregido): el C-rayo que sale de una separación

Sea `L` un conjunto con una separación y `x ∈ L` (el punto impropio). En `L − {x}` se escribe
`Bt a b c := S a c b x` («`b` está entre `a` y `c`»).

* `existe_orden`: hay un orden total estricto en `L − {x}` cuyo «entre» es `Bt`.
* `crayo_de_separacion`: hay un C-rayo en `L − {x}`, estricto (`r X = r Y → X = Y`), cuyo
  «C-está entre» es `Bt`; cumple las condiciones a) y b) del Axioma de Orden de la primera
  versión y su simétrica (sin mínimo).
-/

namespace OrdenII

open Orden OrdenFinal

variable {P : Type*} {L : Set P} {S : P → P → P → P → Prop} {x : P}

/-- `b` está entre `a` y `c` cuando el punto impropio es `x`. -/
abbrev Bt (S : P → P → P → P → Prop) (x a b c : P) : Prop := Sep.EntreX S x a b c

/-- Puntos propios. -/
def Prop' (L : Set P) (x : P) : Set P := {y | y ∈ L ∧ y ≠ x}

section
variable (h : Sep L S)
include h

theorem bt_symm {a b c : P} (k : Bt S x a b c) : Bt S x c b a := h.simA k

/-- `Bt a b c` dice que `b, x` separan a `a` de `c`. -/
theorem bt_iff {a b c : P} : Bt S x a b c ↔ S b x a c :=
  ⟨fun k => h.simC k, fun k => h.simC k⟩

theorem bt_ne {a b c : P} (k : Bt S x a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨h1, h2, h3, -⟩ := h.entre_simetrico k
  exact ⟨h1, h2, h3⟩

theorem bt_mem {a b c : P} (k : Bt S x a b c) :
    a ∈ Prop' L x ∧ b ∈ Prop' L x ∧ c ∈ Prop' L x := by
  obtain ⟨-, -, -, h4, h5, h6, -⟩ := h.entre_simetrico k
  obtain ⟨m1, m2, m3, -⟩ := h.mem k
  exact ⟨⟨m1, h4⟩, ⟨m3, h5⟩, ⟨m2, h6⟩⟩

/-- A lo sumo uno. -/
theorem bt_excl {a b c : P} (k : Bt S x a b c) : ¬ Bt S x a c b := by
  intro k'
  exact h.excl k' k

/-- Transitividad interior. -/
theorem bt_trans {a b c d : P} (k1 : Bt S x a b c) (k2 : Bt S x a c d) : Bt S x a b d :=
  Sep'.entre_trans h k1 k2

/-- Si `b` está entre `a, c` y `c` entre `a, d`, entonces `c` está entre `b, d`. -/
theorem bt_der {a b c d : P} (k1 : Bt S x a b c) (k2 : Bt S x a c d) : Bt S x b c d := by
  have hb := (bt_mem h k1).2.1
  have n1 := bt_ne h k1
  rcases Sep'.lado h ((bt_iff h).1 k2) hb.1 n1.2.2 hb.2 n1.1.symm with t | t
  · exact absurd ((bt_iff h).2 t) (bt_excl h k1)
  · exact (bt_iff h).2 t

/-- Si `b` está entre `a, c` y `c` entre `b, d`, entonces `b` está entre `a, d`. -/
theorem bt_ext {a b c d : P} (k1 : Bt S x a b c) (k2 : Bt S x b c d) : Bt S x a b d := by
  have hd := (bt_mem h k2).2.2
  have n2 := bt_ne h k2
  by_cases hda : d = a
  · subst hda
    exact absurd k1 (bt_excl h (bt_symm h k2))
  rcases Sep'.lado h ((bt_iff h).1 k1) hd.1 n2.2.1.symm hd.2 hda with t | t
  · exact (bt_iff h).2 t
  · exact absurd ((bt_iff h).2 t) (fun t => bt_excl h (bt_symm h k2) t)

theorem bt_tot (hx : x ∈ L) {a b c : P} (ha : a ∈ Prop' L x) (hb : b ∈ Prop' L x)
    (hc : c ∈ Prop' L x) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Bt S x a b c ∨ Bt S x b a c ∨ Bt S x a c b :=
  (h.exactamente_uno ha.1 hb.1 hc.1 hx hab hac hbc ha.2 hb.2 hc.2).1

end

/-! ## El orden -/

/-- `y` está del otro lado de `p` que `q`. -/
def Neg (S : P → P → P → P → Prop) (x p q y : P) : Prop := Bt S x y p q
/-- `y` está del lado de `q`. -/
def Pos (S : P → P → P → P → Prop) (x p q y : P) : Prop := y ≠ p ∧ ¬ Bt S x y p q

/-- El orden con origen `p` y `p < q`. -/
def lt (S : P → P → P → P → Prop) (x p q a b : P) : Prop :=
  (a = p ∧ Pos S x p q b) ∨ (b = p ∧ Neg S x p q a) ∨ (Neg S x p q a ∧ Pos S x p q b) ∨
    (Pos S x p q a ∧ Pos S x p q b ∧ Bt S x p a b) ∨
    (Neg S x p q a ∧ Neg S x p q b ∧ Bt S x a b p)

section
variable (h : Sep L S) (hx : x ∈ L) {p q : P} (hp : p ∈ Prop' L x) (hq : q ∈ Prop' L x)
  (hpq : p ≠ q)
include h hx hp hq hpq

omit hx hp hq hpq in
theorem neg_pos {a c : P} (hc : c ∈ Prop' L x) (ha' : Neg S x p q a) (hc' : Pos S x p q c) :
    Bt S x a p c := by
  by_cases hcq : c = q
  · subst hcq; exact ha'
  have hca : c ≠ a := by rintro rfl; exact hc'.2 ha'
  rcases Sep'.lado h ((bt_iff h).1 ha') hc.1 hc'.1 hc.2 hca with t | t
  · exact (bt_iff h).2 t
  · exact absurd ((bt_iff h).2 t) hc'.2

omit hx hp in
theorem pos_pos {a b : P} (ha' : Pos S x p q a) (hb' : Pos S x p q b) : ¬ Bt S x a p b := by
  intro t
  by_cases hqa : q = a
  · subst hqa; exact hb'.2 (bt_symm h t)
  by_cases hqb : q = b
  · subst hqb; exact ha'.2 t
  rcases Sep'.lado h ((bt_iff h).1 t) hq.1 hpq.symm hq.2 hqa with u | u
  · exact ha'.2 ((bt_iff h).2 u)
  · exact hb'.2 (bt_symm h ((bt_iff h).2 u))

omit hx hp hq hpq in
theorem neg_neg {a b : P} (ha' : Neg S x p q a) (hb' : Neg S x p q b) : ¬ Bt S x a p b :=
  fun t => Sep'.opuestos h ((bt_iff h).1 ha') ((bt_iff h).1 (bt_symm h hb')) ((bt_iff h).1 t)

omit h hx hp hq hpq in
theorem casos (a : P) : a = p ∨ Neg S x p q a ∨ Pos S x p q a := by
  by_cases e : a = p
  · exact Or.inl e
  by_cases n : Bt S x a p q
  · exact Or.inr (Or.inl n)
  · exact Or.inr (Or.inr ⟨e, n⟩)

omit hx hp hq hpq in
theorem neg_ne {a : P} (ha : Neg S x p q a) : a ≠ p := (bt_ne h ha).1

omit hx hp hpq hq in
/-- `a < b < c` implica que `b` está entre `a` y `c`. -/
theorem lt_bt {a b c : P} (hc : c ∈ Prop' L x) (h1 : lt S x p q a b) (h2 : lt S x p q b c) :
    Bt S x a b c := by
  have nn : ∀ {y}, Neg S x p q y → y ≠ p := fun k => neg_ne h k
  have np : ∀ {y}, Neg S x p q y → ¬ Pos S x p q y := fun k k' => k'.2 k
  rcases h1 with ⟨rfl, pb⟩ | ⟨rfl, na⟩ | ⟨na, pb⟩ | ⟨pa, pb, t⟩ | ⟨na, nb, t⟩
  · rcases h2 with ⟨rfl, -⟩ | ⟨rfl, nb⟩ | ⟨nb, -⟩ | ⟨-, -, u⟩ | ⟨nb, -, -⟩
    · exact absurd rfl pb.1
    · exact absurd pb (np nb)
    · exact absurd pb (np nb)
    · exact u
    · exact absurd pb (np nb)
  · rcases h2 with ⟨-, pc⟩ | ⟨rfl, nb⟩ | ⟨nb, -⟩ | ⟨pb, -, -⟩ | ⟨nb, -, -⟩
    · exact neg_pos h hc na pc
    · exact absurd rfl (nn nb)
    · exact absurd rfl (nn nb)
    · exact absurd rfl pb.1
    · exact absurd rfl (nn nb)
  · rcases h2 with ⟨rfl, -⟩ | ⟨rfl, nb⟩ | ⟨nb, -⟩ | ⟨-, -, u⟩ | ⟨nb, -, -⟩
    · exact absurd rfl pb.1
    · exact absurd pb (np nb)
    · exact absurd pb (np nb)
    · exact bt_symm h (bt_ext h (bt_symm h u)
        (bt_symm h (neg_pos h (bt_mem h u).2.1 na pb)))
    · exact absurd pb (np nb)
  · rcases h2 with ⟨rfl, -⟩ | ⟨rfl, nb⟩ | ⟨nb, -⟩ | ⟨-, -, u⟩ | ⟨nb, -, -⟩
    · exact absurd rfl pb.1
    · exact absurd pb (np nb)
    · exact absurd pb (np nb)
    · exact bt_der h t u
    · exact absurd pb (np nb)
  · rcases h2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, pc⟩ | ⟨pb, -, -⟩ | ⟨-, nc, u⟩
    · exact absurd rfl (nn nb)
    · exact t
    · exact bt_ext h t (neg_pos h hc nb pc)
    · exact absurd pb (np nb)
    · exact bt_symm h (bt_der h (bt_symm h u) (bt_symm h t))

omit hx hp hpq hq in
theorem lt_trans' {a b c : P} (h1 : lt S x p q a b) (h2 : lt S x p q b c) :
    lt S x p q a c := by
  have nn : ∀ {y}, Neg S x p q y → y ≠ p := fun k => neg_ne h k
  have np : ∀ {y}, Neg S x p q y → ¬ Pos S x p q y := fun k k' => k'.2 k
  rcases h1 with ⟨rfl, pb⟩ | ⟨rfl, na⟩ | ⟨na, pb⟩ | ⟨pa, pb, t⟩ | ⟨na, nb, t⟩
  · rcases h2 with ⟨rfl, -⟩ | ⟨rfl, nb⟩ | ⟨nb, -⟩ | ⟨-, pc, u⟩ | ⟨nb, -, -⟩
    · exact absurd rfl pb.1
    · exact absurd pb (np nb)
    · exact absurd pb (np nb)
    · exact Or.inl ⟨rfl, pc⟩
    · exact absurd pb (np nb)
  · rcases h2 with ⟨-, pc⟩ | ⟨rfl, nb⟩ | ⟨nb, -⟩ | ⟨pb, -, -⟩ | ⟨nb, -, -⟩
    · exact Or.inr (Or.inr (Or.inl ⟨na, pc⟩))
    · exact absurd rfl (nn nb)
    · exact absurd rfl (nn nb)
    · exact absurd rfl pb.1
    · exact absurd rfl (nn nb)
  · rcases h2 with ⟨rfl, -⟩ | ⟨rfl, nb⟩ | ⟨nb, -⟩ | ⟨-, pc, u⟩ | ⟨nb, -, -⟩
    · exact absurd rfl pb.1
    · exact absurd pb (np nb)
    · exact absurd pb (np nb)
    · exact Or.inr (Or.inr (Or.inl ⟨na, pc⟩))
    · exact absurd pb (np nb)
  · rcases h2 with ⟨rfl, -⟩ | ⟨rfl, nb⟩ | ⟨nb, -⟩ | ⟨-, pc, u⟩ | ⟨nb, -, -⟩
    · exact absurd rfl pb.1
    · exact absurd pb (np nb)
    · exact absurd pb (np nb)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨pa, pc, bt_trans h t u⟩)))
    · exact absurd pb (np nb)
  · rcases h2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, pc⟩ | ⟨pb, -, -⟩ | ⟨-, nc, u⟩
    · exact absurd rfl (nn nb)
    · exact Or.inr (Or.inl ⟨rfl, na⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨na, pc⟩))
    · exact absurd pb (np nb)
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨na, nc, bt_symm h (bt_trans h (bt_symm h u) (bt_symm h t))⟩)))

omit hx hp hpq hq in
theorem lt_irr (a : P) : ¬ lt S x p q a a := by
  rintro (⟨rfl, k⟩ | ⟨rfl, k⟩ | ⟨n, k⟩ | ⟨-, -, t⟩ | ⟨-, -, t⟩)
  · exact k.1 rfl
  · exact neg_ne h k rfl
  · exact k.2 n
  · exact (bt_ne h t).2.2 rfl
  · exact (bt_ne h t).1 rfl

theorem lt_tot {a b : P} (ha : a ∈ Prop' L x) (hb : b ∈ Prop' L x) (hab : a ≠ b) :
    lt S x p q a b ∨ lt S x p q b a := by
  rcases casos (S := S) (x := x) (p := p) (q := q) a with e' | na | pa <;>
    rcases casos (S := S) (x := x) (p := p) (q := q) b with e | nb | pb
  · exact absurd (e'.trans e.symm) hab
  · exact Or.inr (Or.inr (Or.inl ⟨e', nb⟩))
  · exact Or.inl (Or.inl ⟨e', pb⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨e, na⟩))
  · have hap := neg_ne h na
    have hbp := neg_ne h nb
    rcases bt_tot h hx ha hb hp hab hap hbp with t | t | t
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨na, nb, t⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨nb, na, t⟩))))
    · exact absurd t (neg_neg h na nb)
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨na, pb⟩)))
  · exact Or.inr (Or.inl ⟨e, pa⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨nb, pa⟩)))
  · rcases bt_tot h hx hp ha hb pa.1.symm pb.1.symm hab with t | t | t
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨pa, pb, t⟩))))
    · exact absurd t (pos_pos h hq hpq pa pb)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pb, pa, t⟩))))

theorem bt_iff_lt {a b c : P} (ha : a ∈ Prop' L x) (hb : b ∈ Prop' L x) (hc : c ∈ Prop' L x) :
    Bt S x a b c ↔ (lt S x p q a b ∧ lt S x p q b c) ∨ (lt S x p q c b ∧ lt S x p q b a) := by
  constructor
  · intro t
    obtain ⟨n1, n2, n3⟩ := bt_ne h t
    rcases lt_tot h hx hp hq hpq ha hb n1 with k1 | k1 <;>
      rcases lt_tot h hx hp hq hpq hb hc n3 with k2 | k2
    · exact Or.inl ⟨k1, k2⟩
    · -- `b` es el mayor
      rcases lt_tot h hx hp hq hpq ha hc n2 with k3 | k3
      · exact absurd (lt_bt h hb k3 k2) (bt_excl h t)
      · exact absurd (lt_bt h hb k3 k1) (bt_excl h (bt_symm h t))
    · -- `b` es el menor
      rcases lt_tot h hx hp hq hpq ha hc n2 with k3 | k3
      · exact absurd (bt_symm h (lt_bt h hc k1 k3)) (bt_excl h (bt_symm h t))
      · exact absurd (bt_symm h (lt_bt h ha k2 k3)) (bt_excl h t)
    · exact Or.inr ⟨k2, k1⟩
  · rintro (⟨k1, k2⟩ | ⟨k1, k2⟩)
    · exact lt_bt h hc k1 k2
    · exact bt_symm h (lt_bt h ha k1 k2)

end

/-- **Orden total en la recta sin su punto impropio**, cuyo «entre» es el de la separación. -/
theorem existe_orden (h : Sep L S) (hx : x ∈ L) :
    ∃ l : P → P → Prop, (∀ a, ¬ l a a) ∧ (∀ a b c, l a b → l b c → l a c) ∧
      (∀ a ∈ Prop' L x, ∀ b ∈ Prop' L x, a ≠ b → l a b ∨ l b a) ∧
      ∀ a ∈ Prop' L x, ∀ b ∈ Prop' L x, ∀ c ∈ Prop' L x,
        (Bt S x a b c ↔ (l a b ∧ l b c) ∨ (l c b ∧ l b a)) := by
  by_cases hd : ∃ p ∈ Prop' L x, ∃ q ∈ Prop' L x, p ≠ q
  · obtain ⟨p, hp, q, hq, hpq⟩ := hd
    exact ⟨lt S x p q, lt_irr h, fun a b c => lt_trans' h,
      fun a ha b hb => lt_tot h hx hp hq hpq ha hb,
      fun a ha b hb c hc => bt_iff_lt h hx hp hq hpq ha hb hc⟩
  · push Not at hd
    refine ⟨fun _ _ => False, fun _ => id, fun _ _ _ k _ => k,
      fun a ha b hb hab => absurd (hd a ha b hb) hab, fun a ha b hb c hc => ?_⟩
    constructor
    · intro t; exact absurd (hd a ha b hb) (bt_ne h t).1
    · rintro (⟨k, -⟩ | ⟨k, -⟩) <;> exact k.elim

/-- **C-rayo de una separación.** `x` es el punto impropio de la recta `L`. -/
theorem crayo_de_separacion (h : Sep L S) (hx : x ∈ L) :
    ∃ r : P → Set P, EsRayo (Prop' L x) r ∧
      (∀ X ∈ Prop' L x, ∀ Y ∈ Prop' L x, r X = r Y → X = Y) ∧
      (∀ B C D, EntreR (Prop' L x) r B C D ↔ Bt S x C B D) := by
  obtain ⟨l, irr, tr, tot, hb⟩ := existe_orden h hx
  let r : P → Set P := fun X => {Y | Y ∈ Prop' L x ∧ (Y = X ∨ l Y X)}
  have sub : ∀ {X Y}, X ∈ Prop' L x → Y ∈ Prop' L x → (r Y ⊆ r X ↔ Y = X ∨ l Y X) := by
    intro X Y hX hY
    constructor
    · intro hs; exact (hs ⟨hY, Or.inl rfl⟩).2
    · rintro (rfl | k) Z ⟨hZ, hZ'⟩
      · exact ⟨hZ, hZ'⟩
      · rcases hZ' with rfl | k'
        · exact ⟨hZ, Or.inr k⟩
        · exact ⟨hZ, Or.inr (tr _ _ _ k' k)⟩
  have inj : ∀ X ∈ Prop' L x, ∀ Y ∈ Prop' L x, r X = r Y → X = Y := by
    intro X hX Y hY e
    rcases (sub hY hX).1 e.le with k | k
    · exact k
    rcases (sub hX hY).1 e.ge with k' | k'
    · exact k'.symm
    · exact absurd (tr _ _ _ k k') (irr _)
  have men : ∀ {X Y}, X ∈ Prop' L x → Y ∈ Prop' L x → (r Y ⊂ r X ↔ l Y X) := by
    intro X Y hX hY
    constructor
    · intro hs
      rcases (sub hX hY).1 hs.1 with k | k
      · subst k; exact absurd le_rfl hs.2
      · exact k
    · intro k
      refine ⟨(sub hX hY).2 (Or.inr k), fun hs => ?_⟩
      rcases (sub hY hX).1 hs with k' | k'
      · subst k'; exact irr _ k
      · exact irr _ (tr _ _ _ k k')
  refine ⟨r, ⟨fun X _ Y hY => hY.1, fun X hX Y hY => ⟨fun k => (sub hX hY).2 k.2, fun k => ?_⟩⟩,
    inj, ?_⟩
  · have hne : Y ≠ X := fun e => k ⟨hY, Or.inl e⟩
    rcases tot Y hY X hX hne with k' | k'
    · exact absurd ⟨hY, Or.inr k'⟩ k
    · exact (men hY hX).2 k'
  · intro B C D
    unfold EntreR Menor
    constructor
    · rintro ⟨mB, mC, mD, hne, h1, h2⟩
      have hCD : C ≠ D := fun e => hne (e ▸ rfl)
      rw [men mC mD, men mC mB, men mB mD] at h1
      rw [men mD mC, men mD mB, men mB mC] at h2
      rw [hb C mC B mB D mD]
      rcases tot C mC D mD hCD with k | k
      · obtain ⟨a, b⟩ := h2 k; exact Or.inl ⟨b, a⟩
      · obtain ⟨a, b⟩ := h1 k; exact Or.inr ⟨b, a⟩
    · intro t
      obtain ⟨mC, mB, mD⟩ := bt_mem h t
      obtain ⟨-, hCD, -⟩ := bt_ne h t
      refine ⟨mB, mC, mD, fun e => hCD (inj C mC D mD e), ?_, ?_⟩
      · rw [men mC mD, men mC mB, men mB mD]
        intro k
        rcases (hb C mC B mB D mD).1 t with ⟨a, b⟩ | ⟨a, b⟩
        · exact absurd (tr _ _ _ k (tr _ _ _ a b)) (irr _)
        · exact ⟨b, a⟩
      · rw [men mD mC, men mD mB, men mB mC]
        intro k
        rcases (hb C mC B mB D mD).1 t with ⟨a, b⟩ | ⟨a, b⟩
        · exact ⟨b, a⟩
        · exact absurd (tr _ _ _ k (tr _ _ _ a b)) (irr _)

/-- Condiciones a) y b) del Axioma de Orden de la primera versión, ahora como teorema: entre dos
puntos propios distintos hay otro, y ningún punto propio es extremo. -/
theorem sin_extremos (h : Sep L S) (hx : x ∈ L) {a c : P} (ha : a ∈ Prop' L x)
    (hc : c ∈ Prop' L x) (hac : a ≠ c) :
    (∃ b ∈ Prop' L x, Bt S x a b c) ∧ (∃ b ∈ Prop' L x, Bt S x a c b) ∧
      ∃ b ∈ Prop' L x, Bt S x b a c := by
  obtain ⟨b, mb, nb, hb⟩ := h.existe_entre ha.1 hc.1 hx hac ha.2 hc.2
  obtain ⟨d, md, nd, hd⟩ := h.existe_mas_alla ha.1 hc.1 hx hac ha.2 hc.2
  obtain ⟨e, me, ne, he⟩ := h.existe_mas_alla hc.1 ha.1 hx hac.symm hc.2 ha.2
  exact ⟨⟨b, ⟨mb, nb⟩, hb⟩, ⟨d, ⟨md, nd⟩, hd⟩, ⟨e, ⟨me, ne⟩, bt_symm h he⟩⟩

end OrdenII

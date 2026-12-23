import FondosInternos.TrianguloFalla

/-!
# Completación libre de una configuración de puntos y bloques

Toda configuración de puntos y bloques en la que dos bloques distintos comparten a lo sumo dos
puntos (cada bloque con al menos tres puntos, alguno afuera, y al menos cuatro puntos) se extiende a
una geometría de bloques (`GeoBloques`: (i) y (ii)) en la que ningún bloque nuevo contiene cuatro
puntos iniciales (`completacion`).

Construcción: los puntos y bloques son números naturales con nombre (`Nat.pair`): los iniciales, un
punto nuevo por cada par de bloques que comparte exactamente un punto, y un bloque nuevo por cada terna
sin bloque. La pertenencia está fijada por el nombre (`mem`); las etapas solo deciden qué nombres
existen. Cada etapa agrega a la vez todos los bloques que faltan y luego todos los puntos que faltan;
la geometría es la unión de las etapas.

Aplicación (`triangulo_no_sale`): con la configuración de cinco rectas, la propiedad del triángulo
falla en un modelo del sistema completo, en todo nivel.
-/

set_option linter.style.show false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace Dimz.SinEnvolvente.Libre

open Set

variable {I J : Type} [Encodable I] [Encodable J] (R : I → J → Prop)

/-! ## Nombres -/

def ptIni (i : I) : ℕ := Nat.pair 0 (Encodable.encode i)
def ptNuevo (b c : ℕ) : ℕ := Nat.pair 1 (Nat.pair b c)
def blIni (j : J) : ℕ := Nat.pair 0 (Encodable.encode j)
def blNuevo (x y z : ℕ) : ℕ := Nat.pair 1 (Nat.pair x (Nat.pair y z))

theorem ptIni_iny {i i' : I} (h : ptIni i = ptIni i') : i = i' :=
  Encodable.encode_injective (Nat.pair_eq_pair.1 h).2

theorem ptNuevo_iny {b c b' c' : ℕ} (h : ptNuevo b c = ptNuevo b' c') : b = b' ∧ c = c' :=
  Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 h).2

theorem ptIni_ne_ptNuevo (i : I) (b c : ℕ) : ptIni i ≠ ptNuevo b c := fun h => by
  have := (Nat.pair_eq_pair.1 h).1; omega

theorem blIni_iny {j j' : J} (h : blIni j = blIni j') : j = j' :=
  Encodable.encode_injective (Nat.pair_eq_pair.1 h).2

theorem blNuevo_iny {x y z x' y' z' : ℕ} (h : blNuevo x y z = blNuevo x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  have h1 := Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 h).2
  exact ⟨h1.1, Nat.pair_eq_pair.1 h1.2⟩

theorem blIni_ne_blNuevo (j : J) (x y z : ℕ) : blIni j ≠ blNuevo x y z := fun h => by
  have := (Nat.pair_eq_pair.1 h).1; omega

/-- Pertenencia fijada por el nombre. -/
def mem (w β : ℕ) : Prop :=
  (∃ i j, w = ptIni i ∧ β = blIni j ∧ R i j) ∨
  (∃ x y z, β = blNuevo x y z ∧ (w = x ∨ w = y ∨ w = z)) ∨
  (∃ b c, w = ptNuevo b c ∧ (β = b ∨ β = c))

variable {R}

theorem mem_ini_ini {i : I} {j : J} : mem R (ptIni i) (blIni j) ↔ R i j := by
  constructor
  · rintro (⟨i', j', h1, h2, h3⟩ | ⟨x, y, z, h, -⟩ | ⟨b, c, h, -⟩)
    · rw [ptIni_iny h1, blIni_iny h2]; exact h3
    · exact absurd h (blIni_ne_blNuevo j x y z)
    · exact absurd h (ptIni_ne_ptNuevo i b c)
  · intro h; exact Or.inl ⟨i, j, rfl, rfl, h⟩

theorem mem_nuevo {w x y z : ℕ} (h : mem R w (blNuevo x y z)) :
    (w = x ∨ w = y ∨ w = z) ∨ ∃ b c, w = ptNuevo b c ∧ (blNuevo x y z = b ∨ blNuevo x y z = c) := by
  rcases h with ⟨i, j, -, h2, -⟩ | ⟨x', y', z', h, hw⟩ | ⟨b, c, h1, h2⟩
  · exact absurd h2.symm (blIni_ne_blNuevo j x y z)
  · obtain ⟨rfl, rfl, rfl⟩ := blNuevo_iny h
    exact Or.inl hw
  · exact Or.inr ⟨b, c, h1, h2⟩

theorem mem_triple {w x y z : ℕ} (h : w = x ∨ w = y ∨ w = z) : mem R w (blNuevo x y z) :=
  Or.inr (Or.inl ⟨x, y, z, rfl, h⟩)

theorem mem_ptNuevo {b c β : ℕ} (h : mem R (ptNuevo b c) β) :
    β = b ∨ β = c ∨ ∃ x y z, β = blNuevo x y z ∧ (ptNuevo b c = x ∨ ptNuevo b c = y ∨ ptNuevo b c = z) := by
  rcases h with ⟨i, j, h1, -, -⟩ | ⟨x, y, z, h, hw⟩ | ⟨b', c', h1, h2⟩
  · exact absurd h1.symm (ptIni_ne_ptNuevo i b c)
  · exact Or.inr (Or.inr ⟨x, y, z, h, hw⟩)
  · obtain ⟨rfl, rfl⟩ := ptNuevo_iny h1
    rcases h2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)

theorem mem_de_ptNuevo {b c β : ℕ} (h : β = b ∨ β = c) : mem R (ptNuevo b c) β :=
  Or.inr (Or.inr ⟨b, c, rfl, h⟩)

theorem mem_ini_nuevo {i : I} {x y z : ℕ} :
    mem R (ptIni i) (blNuevo x y z) ↔ ptIni i = x ∨ ptIni i = y ∨ ptIni i = z := by
  constructor
  · intro h
    rcases mem_nuevo h with h | ⟨b, c, h, -⟩
    · exact h
    · exact absurd h (ptIni_ne_ptNuevo i b c)
  · exact mem_triple

/-! ## Etapas -/

/-- Una etapa: los puntos y bloques que ya existen. -/
structure St where
  E : Set ℕ
  B : Set ℕ

variable (R)

def nuevosB (s : St) : Set ℕ :=
  {β | ∃ x y z, β = blNuevo x y z ∧ x ∈ s.E ∧ y ∈ s.E ∧ z ∈ s.E ∧ x < y ∧ y < z ∧
    ¬ ∃ γ ∈ s.B, mem R x γ ∧ mem R y γ ∧ mem R z γ}

def B1 (s : St) : Set ℕ := s.B ∪ nuevosB R s

def nuevosE (s : St) : Set ℕ :=
  {w | ∃ b c, w = ptNuevo b c ∧ b ∈ B1 R s ∧ c ∈ B1 R s ∧ b < c ∧
    ∃ v ∈ s.E, mem R v b ∧ mem R v c ∧ ∀ u ∈ s.E, mem R u b → mem R u c → u = v}

def paso (s : St) : St := ⟨s.E ∪ nuevosE R s, B1 R s⟩

def etapa : ℕ → St
  | 0 => ⟨range (ptIni (I := I)), range (blIni (J := J))⟩
  | k + 1 => paso R (etapa k)

/-- Invariantes de una etapa. -/
structure Inv (s : St) : Prop where
  tipoB : ∀ β ∈ s.B, (∃ j : J, β = blIni j) ∨ ∃ x y z, β = blNuevo x y z
  j1 : ∀ b c, ptNuevo b c ∈ s.E → b ∈ s.B ∧ c ∈ s.B ∧ b < c
  j2 : ∀ x y z, blNuevo x y z ∈ s.B → x ∈ s.E ∧ y ∈ s.E ∧ z ∈ s.E ∧ x < y ∧ y < z
  j3 : ∀ β ∈ s.B, ∀ β' ∈ s.B, β ≠ β' → ∀ u ∈ s.E, ∀ v ∈ s.E, ∀ w ∈ s.E, u ≠ v → u ≠ w → v ≠ w →
    mem R u β → mem R v β → mem R w β → mem R u β' → mem R v β' → mem R w β' → False
  j4 : ∀ b c, ptNuevo b c ∈ s.E → ∃ v ∈ s.E, v ≠ ptNuevo b c ∧ mem R v b ∧ mem R v c

variable {R}

theorem nuevo_no_viejo {s : St} {β : ℕ} (h : β ∈ nuevosB R s) : β ∉ s.B := by
  obtain ⟨x, y, z, rfl, -, -, -, -, -, hn⟩ := h
  exact fun hb => hn ⟨_, hb, mem_triple (Or.inl rfl), mem_triple (Or.inr (Or.inl rfl)),
    mem_triple (Or.inr (Or.inr rfl))⟩

/-- Las ternas de los bloques de `B1` son puntos que ya existen, ordenados. -/
theorem B1_terna {s : St} (hI : Inv R s) {x y z : ℕ} (h : blNuevo x y z ∈ B1 R s) :
    x ∈ s.E ∧ y ∈ s.E ∧ z ∈ s.E ∧ x < y ∧ y < z := by
  rcases h with h | ⟨x', y', z', e, h1, h2, h3, h4, h5, -⟩
  · exact hI.j2 x y z h
  · obtain ⟨rfl, rfl, rfl⟩ := blNuevo_iny e
    exact ⟨h1, h2, h3, h4, h5⟩

/-- En un bloque nuevo, los puntos que ya existían son los de su terna. -/
theorem en_nuevo {s : St} (hI : Inv R s) {x y z u : ℕ} (hn : blNuevo x y z ∉ s.B)
    (hu : u ∈ s.E) (h : mem R u (blNuevo x y z)) : u = x ∨ u = y ∨ u = z := by
  rcases mem_nuevo h with h | ⟨b, c, rfl, hb⟩
  · exact h
  · obtain ⟨h1, h2, -⟩ := hI.j1 b c hu
    rcases hb with hb | hb
    · exact absurd (hb ▸ h1) hn
    · exact absurd (hb ▸ h2) hn

/-- Tres valores distintos dentro de `{x, y, z}` con `x < y < z` cubren los tres. -/
theorem cubre3 {u v w x y z : ℕ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : u = x ∨ u = y ∨ u = z) (hv : v = x ∨ v = y ∨ v = z) (hw : w = x ∨ w = y ∨ w = z) :
    (x = u ∨ x = v ∨ x = w) ∧ (y = u ∨ y = v ∨ y = w) ∧ (z = u ∨ z = v ∨ z = w) := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl <;> simp_all

theorem mem_de_cubre {β u v w t : ℕ} (hu : mem R u β) (hv : mem R v β) (hw : mem R w β)
    (ht : t = u ∨ t = v ∨ t = w) : mem R t β := by
  rcases ht with rfl | rfl | rfl <;> assumption

/-- El invariante de tres puntos, para `B1` con los puntos de la etapa. -/
theorem j3_B1 {s : St} (hI : Inv R s) : ∀ β ∈ B1 R s, ∀ β' ∈ B1 R s, β ≠ β' →
    ∀ u ∈ s.E, ∀ v ∈ s.E, ∀ w ∈ s.E, u ≠ v → u ≠ w → v ≠ w →
    mem R u β → mem R v β → mem R w β → mem R u β' → mem R v β' → mem R w β' → False := by
  -- caso: `β` es nuevo
  have nuevo : ∀ β ∈ nuevosB R s, ∀ β' ∈ B1 R s, β ≠ β' →
      ∀ u ∈ s.E, ∀ v ∈ s.E, ∀ w ∈ s.E, u ≠ v → u ≠ w → v ≠ w →
      mem R u β → mem R v β → mem R w β → mem R u β' → mem R v β' → mem R w β' → False := by
    intro β hβ β' hβ' hne u hu v hv w hw huv huw hvw m1 m2 m3 m1' m2' m3'
    have hβn := nuevo_no_viejo hβ
    obtain ⟨x, y, z, rfl, hx, hy, hz, hxy, hyz, hsin⟩ := hβ
    have c := cubre3 huv huw hvw (en_nuevo hI hβn hu m1) (en_nuevo hI hβn hv m2)
      (en_nuevo hI hβn hw m3)
    have mx := mem_de_cubre m1' m2' m3' c.1
    have my := mem_de_cubre m1' m2' m3' c.2.1
    have mz := mem_de_cubre m1' m2' m3' c.2.2
    rcases hβ' with hβ' | hβ'
    · exact hsin ⟨β', hβ', mx, my, mz⟩
    · have hβ'n := nuevo_no_viejo hβ'
      obtain ⟨x', y', z', rfl, -, -, -, hxy', hyz', -⟩ := hβ'
      have ex := en_nuevo hI hβ'n hx mx
      have ey := en_nuevo hI hβ'n hy my
      have ez := en_nuevo hI hβ'n hz mz
      apply hne
      have : x = x' ∧ y = y' ∧ z = z' := by omega
      rw [this.1, this.2.1, this.2.2]
  intro β hβ β' hβ' hne u hu v hv w hw huv huw hvw m1 m2 m3 m1' m2' m3'
  rcases hβ with hβ | hβ
  · rcases hβ' with hβ' | hβ'
    · exact hI.j3 β hβ β' hβ' hne u hu v hv w hw huv huw hvw m1 m2 m3 m1' m2' m3'
    · exact nuevo β' hβ' β (Or.inl hβ) (Ne.symm hne) u hu v hv w hw huv huw hvw m1' m2' m3'
        m1 m2 m3
  · exact nuevo β hβ β' hβ' hne u hu v hv w hw huv huw hvw m1 m2 m3 m1' m2' m3'

/-- Un punto recién creado solo está en los dos bloques que lo crearon (entre los de `B1`). -/
theorem fresco {s : St} (hI : Inv R s) {b c β : ℕ} (hf : ptNuevo b c ∉ s.E)
    (hβ : β ∈ B1 R s) (h : mem R (ptNuevo b c) β) : β = b ∨ β = c := by
  rcases mem_ptNuevo h with h | h | ⟨x, y, z, rfl, ht⟩
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨hx, hy, hz, -, -⟩ := B1_terna hI hβ
    exfalso
    rcases ht with ht | ht | ht
    · exact hf (ht ▸ hx)
    · exact hf (ht ▸ hy)
    · exact hf (ht ▸ hz)

/-- **El paso conserva los invariantes.** -/
theorem inv_paso {s : St} (hI : Inv R s) : Inv R (paso R s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    rcases hβ with hβ | ⟨x, y, z, rfl, -⟩
    · exact hI.tipoB β hβ
    · exact Or.inr ⟨x, y, z, rfl⟩
  · intro b c h
    rcases h with h | ⟨b', c', e, hb, hc, hbc, -⟩
    · obtain ⟨h1, h2, h3⟩ := hI.j1 b c h
      exact ⟨Or.inl h1, Or.inl h2, h3⟩
    · obtain ⟨rfl, rfl⟩ := ptNuevo_iny e
      exact ⟨hb, hc, hbc⟩
  · intro x y z h
    obtain ⟨hx, hy, hz, h1, h2⟩ := B1_terna hI h
    exact ⟨Or.inl hx, Or.inl hy, Or.inl hz, h1, h2⟩
  · intro β hβ β' hβ' hne u hu v hv w hw huv huw hvw m1 m2 m3 m1' m2' m3'
    -- un punto fresco común es el punto de `β, β'`
    have fr : ∀ t ∈ (paso R s).E, t ∉ s.E → mem R t β → mem R t β' →
        ∃ b c, t = ptNuevo b c ∧ ((β = b ∧ β' = c) ∨ (β = c ∧ β' = b)) ∧ b < c ∧
          ∀ a ∈ s.E, mem R a b → mem R a c → ∀ a' ∈ s.E, mem R a' b → mem R a' c → a = a' := by
      intro t ht hts mt mt'
      rcases ht with ht | ⟨b, c, rfl, hb, hc, hbc, v0, -, -, -, huniq⟩
      · exact absurd ht hts
      have e1 := fresco hI hts hβ mt
      have e2 := fresco hI hts hβ' mt'
      refine ⟨b, c, rfl, ?_, hbc, fun a ha m1 m2 a' ha' m1' m2' =>
        (huniq a ha m1 m2).trans (huniq a' ha' m1' m2').symm⟩
      rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hne
    -- dos puntos frescos comunes son iguales
    have dos_fr : ∀ t ∈ (paso R s).E, ∀ t' ∈ (paso R s).E, t ∉ s.E → t' ∉ s.E →
        mem R t β → mem R t β' → mem R t' β → mem R t' β' → t = t' := by
      intro t ht t' ht' h1 h2 a1 a2 a3 a4
      obtain ⟨b, c, rfl, hbc, hlt, -⟩ := fr t ht h1 a1 a2
      obtain ⟨b', c', rfl, hbc', hlt', -⟩ := fr t' ht' h2 a3 a4
      have : b = b' ∧ c = c' := by
        rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hbc' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          omega
      rw [this.1, this.2]
    -- un fresco y dos viejos: imposible
    have uno_fr : ∀ t ∈ (paso R s).E, t ∉ s.E → mem R t β → mem R t β' →
        ∀ a ∈ s.E, ∀ a' ∈ s.E, a ≠ a' → mem R a β → mem R a β' → mem R a' β → mem R a' β' →
        False := by
      intro t ht hts mt mt' a ha a' ha' haa' ma ma' ma2 ma2'
      obtain ⟨b, c, rfl, hbc, -, huniq⟩ := fr t ht hts mt mt'
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact haa' (huniq a ha ma ma' a' ha' ma2 ma2')
      · exact haa' (huniq a ha ma' ma a' ha' ma2' ma2)
    by_cases hu' : u ∈ s.E <;> by_cases hv' : v ∈ s.E <;> by_cases hw' : w ∈ s.E
    · exact j3_B1 hI β hβ β' hβ' hne u hu' v hv' w hw' huv huw hvw m1 m2 m3 m1' m2' m3'
    · exact uno_fr w hw hw' m3 m3' u hu' v hv' huv m1 m1' m2 m2'
    · exact uno_fr v hv hv' m2 m2' u hu' w hw' huw m1 m1' m3 m3'
    · exact hvw (dos_fr v hv w hw hv' hw' m2 m2' m3 m3')
    · exact uno_fr u hu hu' m1 m1' v hv' w hw' hvw m2 m2' m3 m3'
    · exact huw (dos_fr u hu w hw hu' hw' m1 m1' m3 m3')
    · exact huv (dos_fr u hu v hv hu' hv' m1 m1' m2 m2')
    · exact huv (dos_fr u hu v hv hu' hv' m1 m1' m2 m2')
  · intro b c h
    by_cases hs : ptNuevo b c ∈ s.E
    · obtain ⟨v, hv, h1, h2, h3⟩ := hI.j4 b c hs
      exact ⟨v, Or.inl hv, h1, h2, h3⟩
    · rcases h with h | ⟨b', c', e, -, -, -, v, hv, m1, m2, -⟩
      · exact absurd h hs
      · obtain ⟨rfl, rfl⟩ := ptNuevo_iny e
        exact ⟨v, Or.inl hv, fun e => hs (e ▸ hv), m1, m2⟩

/-! ## Todas las etapas -/

variable (R)

/-- Hipótesis sobre la configuración inicial. -/
structure Hip : Prop where
  h1 : ∀ j j' : J, j ≠ j' → ∀ a b c : I, a ≠ b → a ≠ c → b ≠ c →
    R a j → R b j → R c j → R a j' → R b j' → R c j' → False
  h2 : ∀ j : J, ∃ a b c : I, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ R a j ∧ R b j ∧ R c j
  h3 : ∀ j : J, ∃ a : I, ¬ R a j
  h4 : ∃ a b c d : I, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

variable {R}

theorem inv_cero (H : Hip R) : Inv R (etapa R 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro β ⟨j, rfl⟩; exact Or.inl ⟨j, rfl⟩
  · rintro b c ⟨i, h⟩; exact absurd h (ptIni_ne_ptNuevo i b c)
  · rintro x y z ⟨j, h⟩; exact absurd h (blIni_ne_blNuevo j x y z)
  · rintro β ⟨j, rfl⟩ β' ⟨j', rfl⟩ hne u ⟨a, rfl⟩ v ⟨b, rfl⟩ w ⟨c, rfl⟩ huv huw hvw
      m1 m2 m3 m1' m2' m3'
    rw [mem_ini_ini] at m1 m2 m3 m1' m2' m3'
    exact H.h1 j j' (fun e => hne (e ▸ rfl)) a b c (fun e => huv (e ▸ rfl))
      (fun e => huw (e ▸ rfl)) (fun e => hvw (e ▸ rfl)) m1 m2 m3 m1' m2' m3'
  · rintro b c ⟨i, h⟩; exact absurd h (ptIni_ne_ptNuevo i b c)

theorem inv_etapa (H : Hip R) : ∀ k, Inv R (etapa R k)
  | 0 => inv_cero H
  | k + 1 => inv_paso (inv_etapa H k)

theorem E_mono {k K : ℕ} (hk : k ≤ K) : (etapa R k).E ⊆ (etapa R K).E := by
  induction K, hk using Nat.le_induction with
  | base => exact subset_refl _
  | succ K _ ih => exact ih.trans subset_union_left

theorem B_mono {k K : ℕ} (hk : k ≤ K) : (etapa R k).B ⊆ (etapa R K).B := by
  induction K, hk using Nat.le_induction with
  | base => exact subset_refl _
  | succ K _ ih => exact ih.trans subset_union_left

variable (R)

/-- Los puntos de la completación. -/
def Pt := {w : ℕ // ∃ k, w ∈ (etapa R k).E}

/-- El bloque de un nombre. -/
def blk (β : ℕ) : Set (Pt R) := {p | mem R p.1 β}

variable {R}

theorem tres_aux (H : Hip R) {K x y z : ℕ} (hx : x ∈ (etapa R K).E) (hy : y ∈ (etapa R K).E)
    (hz : z ∈ (etapa R K).E) (hxy : x < y) (hyz : y < z) :
    ∃ β ∈ (etapa R (K + 1)).B, mem R x β ∧ mem R y β ∧ mem R z β := by
  by_cases h : ∃ γ ∈ (etapa R K).B, mem R x γ ∧ mem R y γ ∧ mem R z γ
  · obtain ⟨γ, hγ, h1⟩ := h
    exact ⟨γ, B_mono (Nat.le_succ K) hγ, h1⟩
  · exact ⟨blNuevo x y z, Or.inr ⟨x, y, z, rfl, hx, hy, hz, hxy, hyz, h⟩,
      mem_triple (Or.inl rfl), mem_triple (Or.inr (Or.inl rfl)), mem_triple (Or.inr (Or.inr rfl))⟩

theorem pt_ne {p q : Pt R} (h : p ≠ q) : p.1 ≠ q.1 := fun e => h (Subtype.ext e)

/-- **La completación es una geometría de bloques.** -/
def geo (H : Hip R) : GeoBloques (Pt R) where
  B := {S | ∃ β, (∃ k, β ∈ (etapa R k).B) ∧ S = blk R β}
  tres x y z hxy hxz hyz := by
    obtain ⟨kx, hx⟩ := x.2
    obtain ⟨ky, hy⟩ := y.2
    obtain ⟨kz, hz⟩ := z.2
    have hx' := E_mono (show kx ≤ kx + ky + kz by omega) hx
    have hy' := E_mono (show ky ≤ kx + ky + kz by omega) hy
    have hz' := E_mono (show kz ≤ kx + ky + kz by omega) hz
    have n1 := pt_ne hxy
    have n2 := pt_ne hxz
    have n3 := pt_ne hyz
    have fin : ∀ β, β ∈ (etapa R (kx + ky + kz + 1)).B → mem R x.1 β → mem R y.1 β →
        mem R z.1 β → ∃ b ∈ {S | ∃ β, (∃ k, β ∈ (etapa R k).B) ∧ S = blk R β},
          x ∈ b ∧ y ∈ b ∧ z ∈ b := fun β hβ m1 m2 m3 =>
      ⟨blk R β, ⟨β, ⟨_, hβ⟩, rfl⟩, m1, m2, m3⟩
    rcases Nat.lt_or_gt_of_ne n1 with a1 | a1 <;> rcases Nat.lt_or_gt_of_ne n2 with a2 | a2 <;>
      rcases Nat.lt_or_gt_of_ne n3 with a3 | a3
    · obtain ⟨β, hβ, m1, m2, m3⟩ := tres_aux H hx' hy' hz' a1 a3; exact fin β hβ m1 m2 m3
    · obtain ⟨β, hβ, m1, m3, m2⟩ := tres_aux H hx' hz' hy' a2 a3; exact fin β hβ m1 m2 m3
    · omega
    · obtain ⟨β, hβ, m3, m1, m2⟩ := tres_aux H hz' hx' hy' a2 a1; exact fin β hβ m1 m2 m3
    · obtain ⟨β, hβ, m2, m1, m3⟩ := tres_aux H hy' hx' hz' a1 a2; exact fin β hβ m1 m2 m3
    · omega
    · obtain ⟨β, hβ, m2, m3, m1⟩ := tres_aux H hy' hz' hx' a3 a2; exact fin β hβ m1 m2 m3
    · obtain ⟨β, hβ, m3, m2, m1⟩ := tres_aux H hz' hy' hx' a3 a1; exact fin β hβ m1 m2 m3
  unico b hb b' hb' x y z hxy hxz hyz hx hy hz hx' hy' hz' := by
    obtain ⟨β, ⟨kb, hβ⟩, rfl⟩ := hb
    obtain ⟨β', ⟨kb', hβ'⟩, rfl⟩ := hb'
    by_cases e : β = β'
    · rw [e]
    exfalso
    obtain ⟨kx, ex⟩ := x.2
    obtain ⟨ky, ey⟩ := y.2
    obtain ⟨kz, ez⟩ := z.2
    set K := kb + kb' + kx + ky + kz
    exact (inv_etapa H K).j3 β (B_mono (by omega) hβ) β' (B_mono (by omega) hβ') e
      x.1 (E_mono (by omega) ex) y.1 (E_mono (by omega) ey) z.1 (E_mono (by omega) ez)
      (pt_ne hxy) (pt_ne hxz) (pt_ne hyz) hx hy hz hx' hy' hz'
  dos b hb b' hb' hne x hx hx' := by
    obtain ⟨β, ⟨kb, hβ⟩, rfl⟩ := hb
    obtain ⟨β', ⟨kb', hβ'⟩, rfl⟩ := hb'
    have hββ : β ≠ β' := fun e => hne (by rw [e])
    obtain ⟨kx, ex⟩ := x.2
    set K := kb + kb' + kx
    have hβK := B_mono (show kb ≤ K by omega) hβ
    have hβ'K := B_mono (show kb' ≤ K by omega) hβ'
    have exK := E_mono (show kx ≤ K by omega) ex
    by_cases hv : ∃ v ∈ (etapa R K).E, v ≠ x.1 ∧ mem R v β ∧ mem R v β'
    · obtain ⟨v, hvK, hvx, m1, m2⟩ := hv
      exact ⟨⟨v, K, hvK⟩, fun e => hvx (congrArg Subtype.val e), m1, m2⟩
    push Not at hv
    have uniq : ∀ u ∈ (etapa R K).E, mem R u β → mem R u β' → u = x.1 := fun u hu m1 m2 => by
      by_contra h; exact hv u hu h m1 m2
    -- el punto nuevo de los dos bloques, en orden
    have key : ∀ b c, b < c → b ∈ (etapa R K).B → c ∈ (etapa R K).B →
        (∀ u ∈ (etapa R K).E, mem R u b → mem R u c → u = x.1) → mem R x.1 b → mem R x.1 c →
        ptNuevo b c ∈ (etapa R (K + 1)).E ∧ ptNuevo b c ≠ x.1 := by
      intro b c hbc hb hc hu m1 m2
      refine ⟨Or.inr ⟨b, c, rfl, Or.inl hb, Or.inl hc, hbc, x.1, exK, m1, m2, hu⟩, ?_⟩
      intro e
      by_cases hs : ptNuevo b c ∈ (etapa R K).E
      · obtain ⟨v, hvK, hvw, m1', m2'⟩ := (inv_etapa H K).j4 b c hs
        exact hvw ((hu v hvK m1' m2').trans e.symm)
      · exact hs (e ▸ exK)
    rcases Nat.lt_or_gt_of_ne hββ with h | h
    · obtain ⟨hw, hne'⟩ := key β β' h hβK hβ'K uniq hx hx'
      exact ⟨⟨ptNuevo β β', K + 1, hw⟩, fun e => hne' (congrArg Subtype.val e),
        mem_de_ptNuevo (Or.inl rfl), mem_de_ptNuevo (Or.inr rfl)⟩
    · obtain ⟨hw, hne'⟩ := key β' β h hβ'K hβK (fun u hu m1 m2 => uniq u hu m2 m1) hx' hx
      exact ⟨⟨ptNuevo β' β, K + 1, hw⟩, fun e => hne' (congrArg Subtype.val e),
        mem_de_ptNuevo (Or.inr rfl), mem_de_ptNuevo (Or.inl rfl)⟩
  grande b hb := by
    obtain ⟨β, ⟨k, hβ⟩, rfl⟩ := hb
    rcases (inv_etapa H k).tipoB β hβ with ⟨j, rfl⟩ | ⟨x, y, z, rfl⟩
    · obtain ⟨a, b, c, h1, h2, h3, ra, rb, rc⟩ := H.h2 j
      refine ⟨⟨ptIni a, 0, a, rfl⟩, ⟨ptIni b, 0, b, rfl⟩, ⟨ptIni c, 0, c, rfl⟩, ?_, ?_, ?_,
        mem_ini_ini.2 ra, mem_ini_ini.2 rb, mem_ini_ini.2 rc⟩
      · exact fun e => h1 (ptIni_iny (congrArg Subtype.val e))
      · exact fun e => h2 (ptIni_iny (congrArg Subtype.val e))
      · exact fun e => h3 (ptIni_iny (congrArg Subtype.val e))
    · obtain ⟨hx, hy, hz, hxy, hyz⟩ := (inv_etapa H k).j2 x y z hβ
      refine ⟨⟨x, k, hx⟩, ⟨y, k, hy⟩, ⟨z, k, hz⟩, ?_, ?_, ?_, mem_triple (Or.inl rfl),
        mem_triple (Or.inr (Or.inl rfl)), mem_triple (Or.inr (Or.inr rfl))⟩
      · exact fun e => by have := congrArg Subtype.val e; simp at this; omega
      · exact fun e => by have := congrArg Subtype.val e; simp at this; omega
      · exact fun e => by have := congrArg Subtype.val e; simp at this; omega
  propio b hb := by
    obtain ⟨β, ⟨k, hβ⟩, rfl⟩ := hb
    rcases (inv_etapa H k).tipoB β hβ with ⟨j, rfl⟩ | ⟨x, y, z, rfl⟩
    · obtain ⟨a, ha⟩ := H.h3 j
      exact ⟨⟨ptIni a, 0, a, rfl⟩, fun h => ha (mem_ini_ini.1 h)⟩
    · obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩ := H.h4
      have i1 := fun e => h1 (ptIni_iny e)
      have i2 := fun e => h2 (ptIni_iny e)
      have i3 := fun e => h3 (ptIni_iny e)
      have i4 := fun e => h4 (ptIni_iny e)
      have i5 := fun e => h5 (ptIni_iny e)
      have i6 := fun e => h6 (ptIni_iny e)
      by_contra hc
      push Not at hc
      have ma := mem_ini_nuevo.1 (hc ⟨ptIni a, 0, a, rfl⟩)
      have mb := mem_ini_nuevo.1 (hc ⟨ptIni b, 0, b, rfl⟩)
      have mc := mem_ini_nuevo.1 (hc ⟨ptIni c, 0, c, rfl⟩)
      have md := mem_ini_nuevo.1 (hc ⟨ptIni d, 0, d, rfl⟩)
      rcases ma with ea | ea | ea <;> rcases mb with eb | eb | eb <;>
        rcases mc with ec | ec | ec <;> rcases md with ed | ed | ed <;>
        first
        | exact i1 (ea.trans eb.symm) | exact i2 (ea.trans ec.symm) | exact i3 (ea.trans ed.symm)
        | exact i4 (eb.trans ec.symm) | exact i5 (eb.trans ed.symm) | exact i6 (ec.trans ed.symm)
  hay := by
    obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩ := H.h4
    refine ⟨⟨ptIni a, 0, a, rfl⟩, ⟨ptIni b, 0, b, rfl⟩, ⟨ptIni c, 0, c, rfl⟩, ?_, ?_, ?_⟩
    · exact fun e => h1 (ptIni_iny (congrArg Subtype.val e))
    · exact fun e => h2 (ptIni_iny (congrArg Subtype.val e))
    · exact fun e => h4 (ptIni_iny (congrArg Subtype.val e))

/-- Los puntos iniciales dentro de la completación. -/
def ι (i : I) : Pt R := ⟨ptIni i, 0, i, rfl⟩

theorem ι_iny : Function.Injective (ι (R := R)) := fun a b e =>
  ptIni_iny (congrArg Subtype.val e)

/-- Los bloques iniciales siguen siendo bloques, con los mismos puntos iniciales. -/
theorem bloque_ini (H : Hip R) (j : J) :
    ∃ b ∈ (geo H).B, ∀ a, ι a ∈ b ↔ R a j :=
  ⟨blk R (blIni j), ⟨blIni j, ⟨0, j, rfl⟩, rfl⟩, fun a => mem_ini_ini⟩

/-- **Un bloque con cuatro puntos iniciales es un bloque inicial.** -/
theorem cuatro_ini (H : Hip R) {b : Set (Pt R)} (hb : b ∈ (geo H).B) {a1 a2 a3 a4 : I}
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4) (h23 : a2 ≠ a3) (h24 : a2 ≠ a4)
    (h34 : a3 ≠ a4) (m1 : ι a1 ∈ b) (m2 : ι a2 ∈ b) (m3 : ι a3 ∈ b) (m4 : ι a4 ∈ b) :
    ∃ j, ∀ a, ι a ∈ b ↔ R a j := by
  obtain ⟨β, ⟨k, hβ⟩, rfl⟩ := hb
  rcases (inv_etapa H k).tipoB β hβ with ⟨j, rfl⟩ | ⟨x, y, z, rfl⟩
  · exact ⟨j, fun a => mem_ini_ini⟩
  · exfalso
    have i1 := fun e => h12 (ptIni_iny e)
    have i2 := fun e => h13 (ptIni_iny e)
    have i3 := fun e => h14 (ptIni_iny e)
    have i4 := fun e => h23 (ptIni_iny e)
    have i5 := fun e => h24 (ptIni_iny e)
    have i6 := fun e => h34 (ptIni_iny e)
    have ma := mem_ini_nuevo.1 m1
    have mb := mem_ini_nuevo.1 m2
    have mc := mem_ini_nuevo.1 m3
    have md := mem_ini_nuevo.1 m4
    rcases ma with ea | ea | ea <;> rcases mb with eb | eb | eb <;>
      rcases mc with ec | ec | ec <;> rcases md with ed | ed | ed <;>
      first
      | exact i1 (ea.trans eb.symm) | exact i2 (ea.trans ec.symm) | exact i3 (ea.trans ed.symm)
      | exact i4 (eb.trans ec.symm) | exact i5 (eb.trans ed.symm) | exact i6 (ec.trans ed.symm)

/-- **Completación libre.** -/
theorem completacion (H : Hip R) : ∃ (P : Type) (g : GeoBloques P) (ι : I → P),
    Function.Injective ι ∧ (∀ j, ∃ b ∈ g.B, ∀ a, ι a ∈ b ↔ R a j) ∧
    ∀ b ∈ g.B, ∀ a1 a2 a3 a4 : I, a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
      ι a1 ∈ b → ι a2 ∈ b → ι a3 ∈ b → ι a4 ∈ b → ∃ j, ∀ a, ι a ∈ b ↔ R a j :=
  ⟨Pt R, geo H, ι, ι_iny, bloque_ini H, fun b hb a1 a2 a3 a4 h12 h13 h14 h23 h24 h34 m1 m2 m3 m4 =>
    cuatro_ini H hb h12 h13 h14 h23 h24 h34 m1 m2 m3 m4⟩

end Dimz.SinEnvolvente.Libre

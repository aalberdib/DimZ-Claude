import Secciones.S11_14

/-!
# Secciones 17 a 19 del paper frente a la opción 1

* §17: c-cardinalidad (Props. 109–113). 112 vale igual (falta un paso, aquí completo). 113:
  la prueba del texto usa `M = máx + 1` sin `m` (falso en la opción 1) y un paso inválido;
  prueba nueva sin paralelas (`prop113_sin_paralelas`) y en `LibreP` (`Contraejemplos`).
* §18: las clases `m(x,k)` y `M(x,k)` son vacías en todo modelo, incluso exigiendo solo pares
  no congruentes; en su lugar, el espectro `{M(A,B) : B ∈ [δA]} = [δA, ∞)`.
* §19: conjuntos linealizables = preórdenes totales (no usa axiomas de conglomerado).

Todo vale en niveles enteros cualesquiera (no se supone `δ ≥ 0`).
-/

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

set_option warn.classDefReducibility false in
attribute [local instance] congSetoid

/-! ## §17. c-cardinalidad -/

/-- **Proposición 109** (vale igual): `U ⊆ V ⟹ |U|_c ≤ |V|_c`. -/
theorem prop109 {U V : Set 𝒞} (h : U ⊆ V) :
    Cardinal.mk (Quotient.mk (congSetoid (𝒞 := 𝒞)) '' U) ≤
      Cardinal.mk (Quotient.mk (congSetoid (𝒞 := 𝒞)) '' V) :=
  Cardinal.mk_le_mk_of_subset (Set.image_mono h)

/-- **Proposición 110** (vale igual): `|U|_c ≤ |U|`. -/
theorem prop110 (U : Set 𝒞) : Cardinal.mk (Quotient.mk (congSetoid (𝒞 := 𝒞)) '' U) ≤ Cardinal.mk U :=
  Cardinal.mk_image_le

/-- **Proposición 112** (vale igual, con el paso que falta): en todo nivel `x ∈ ℤ` hay una
sucesión de objetos dos a dos no congruentes. -/
theorem prop112 [Ax2O 𝒞] [Ax3O 𝒞] (x : ℤ) :
    ∃ f : ℕ → 𝒞, (∀ n, δ (f n) = x) ∧ ∀ i j, f i ≅ₜ f j → i = j := by
  obtain ⟨A₀, hA₀⟩ := prop4_delta_sobreyectiva (𝒞 := 𝒞) x
  have h : ∀ n : ℕ, ∃ C : 𝒞, δ C = x ∧ ∃ B : 𝒞, δ B = x + n + 1 ∧ B ≅ₜ A₀ ⇧ C := by
    intro n
    obtain ⟨B, hB, hAB⟩ := prop16a A₀ (y := x + n + 1) (by omega)
    obtain ⟨C, hC, hBC⟩ := Ax3O.ax3a A₀ B (by omega) hAB x (by omega)
    exact ⟨C, hC, B, hB, hBC⟩
  choose f hf B hB hBf using h
  refine ⟨f, hf, fun i j hij => ?_⟩
  have h1 : B i ≅ₜ B j := (hBf i).trans ((arribaO_cong_der hij).trans (hBf j).symm)
  have h2 := h1.1
  rw [hB i, hB j] at h2
  omega

/-- **Proposición 112** en términos de c-cardinalidad: `|[x]|_c` es infinita. -/
theorem prop112_infinito [Ax2O 𝒞] [Ax3O 𝒞] (x : ℤ) :
    (Quotient.mk (congSetoid (𝒞 := 𝒞)) '' Zesp x).Infinite := by
  obtain ⟨f, hf, hinj⟩ := prop112 (𝒞 := 𝒞) x
  refine Set.infinite_of_injective_forall_mem
    (f := fun n => Quotient.mk (congSetoid (𝒞 := 𝒞)) (f n)) (fun i j h => ?_) fun n => ?_
  · exact hinj i j (Quotient.exact h)
  · exact ⟨f n, hf n, rfl⟩

/-- **Proposición 113, prueba nueva sin paralelas** (caso a del texto, por inducción con una
cota inferior común que baja un nivel en cada paso): si toda pareja tiene `m`, `t_*(A)`
tiene infinitas clases. -/
theorem prop113_sin_paralelas [Ax1 𝒞] [Ax2O 𝒞] [Ax3O 𝒞] (hm : ∀ X Y : 𝒞, mExiste X Y)
    (A : 𝒞) : ∃ f : ℕ → 𝒞, (∀ n, f n ∈ tInf A) ∧ ∀ i j, f i ≅ₜ f j → i = j := by
  have hstep : ∀ L : 𝒞, ∃ B : 𝒞, δ L < δ A ∧ L ≤ᵤ A →
      δ B = δ A - 1 ∧ A ≅ₜ L ⇧ B := by
    intro L
    by_cases h : δ L < δ A ∧ L ≤ᵤ A
    · obtain ⟨B, hB, hAB⟩ := Ax3O.ax3a L A h.1 h.2 (δ A - 1) (by omega)
      exact ⟨B, fun _ => ⟨hB, hAB⟩⟩
    · exact ⟨L, fun h' => absurd h' h⟩
  choose nxt hnxt using hstep
  obtain ⟨L₀, hL₀, hL₀A⟩ := prop16b A (z := δ A - 1) (by omega)
  let Ls : ℕ → 𝒞 := fun n => Nat.rec L₀ (fun _ L => L ⇩ nxt L) n
  have hLs_succ : ∀ n, Ls (n + 1) = Ls n ⇩ nxt (Ls n) := fun _ => rfl
  have inv : ∀ n, δ (Ls n) < δ A ∧ Ls n ≤ᵤ A := by
    intro n
    induction n with
    | zero => exact ⟨show δ L₀ < δ A by omega, hL₀A⟩
    | succ n ih =>
      rw [hLs_succ]
      have hle := (prop30bO (hm (Ls n) (nxt (Ls n)))).1
      exact ⟨lt_of_le_of_lt (obs3_1 hle) ih.1, prop15c hle ih.2⟩
  have spec : ∀ n, δ (nxt (Ls n)) = δ A - 1 ∧ A ≅ₜ Ls n ⇧ nxt (Ls n) := fun n => hnxt _ (inv n)
  have mono : ∀ n j, Ls (n + j) ≤ᵤ Ls n := by
    intro n j
    induction j with
    | zero => exact prop15a _
    | succ j ih =>
      rw [← add_assoc, hLs_succ]
      exact prop15c (prop30bO (hm _ _)).1 ih
  have below : ∀ k m, k < m → Ls m ≤ᵤ nxt (Ls k) := by
    intro k m hkm
    obtain ⟨j, rfl⟩ : ∃ j, m = (k + 1) + j := ⟨m - (k + 1), by omega⟩
    refine prop15c (mono (k + 1) j) ?_
    rw [hLs_succ]
    exact (prop30bO (hm _ _)).2
  have key : ∀ k m, k < m → ¬ nxt (Ls k) ≅ₜ nxt (Ls m) := by
    intro k m hkm h
    have hLm : Ls m ≤ᵤ nxt (Ls m) := le_of_le_cong (below k m hkm) h
    have hA : A ≅ₜ nxt (Ls m) := (spec m).2.trans (prop29cO.1 hLm)
    have h1 := hA.1
    have h2 := (spec m).1
    omega
  refine ⟨fun n => nxt (Ls n), fun n => ?_, fun i j h => ?_⟩
  · show nxt (Ls n) ∈ tInf A
    obtain ⟨hδ, hA⟩ := spec n
    have hle : nxt (Ls n) ≤ᵤ A := le_of_le_cong (prop29bO _ _).2 hA.symm
    exact ⟨hδ, (prop13_nota (show δ A = δ (nxt (Ls n)) + 1 by omega)).1 hle⟩
  · rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd h (key i j hij)
    · exact hij
    · exact absurd h.symm (key j i hij)

/-! ## §18. Conglomerados `m(x,k)`, `M(x,k)` -/

/-- **Espectro de `M`** (sustituto de la §18): para `y > δA` hay `B ∈ [δA]`, `B ≇ A`,
con `M(A,B) = y`. -/
theorem espectroM [Ax2O 𝒞] [Ax3O 𝒞] (A : 𝒞) {y : ℤ} (hy : δ A < y) :
    ∃ B : 𝒞, δ B = δ A ∧ ¬ A ≅ₜ B ∧ MValO A B = y := by
  obtain ⟨G, hG, hAG⟩ := prop16a A (y := y) hy.le
  obtain ⟨B, hB, hGB, hn⟩ := prop41aO (by omega : δ A < δ G) hAG
  refine ⟨B, hB, hn, ?_⟩
  rw [← (arriba_specO A B).1, ← hGB.1, hG]

/-- El espectro completo: `{M(A,B) : B ∈ [δA]} = {y : y ≥ δA}`. -/
theorem espectroM_eq [Ax2O 𝒞] [Ax3O 𝒞] (A : 𝒞) :
    {y | ∃ B : 𝒞, δ B = δ A ∧ MValO A B = y} = {y | δ A ≤ y} := by
  ext y
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact (le_MValO ⟨A ⇧ B, mem_orbSup2.2 (prop29bO A B)⟩).1
  · intro hy
    rcases (show δ A ≤ y from hy).lt_or_eq with h | h
    · obtain ⟨B, hB, -, hM⟩ := espectroM A h
      exact ⟨B, hB, hM⟩
    · exact ⟨A, rfl, by rw [(obs4_6O (cong_refl A)).2.2, h]⟩

/-- **§18: la clase `M(x,k)` es vacía** (aun exigiendo solo pares no congruentes). -/
theorem no_hay_Mxk [Ax2O 𝒞] [Ax3O 𝒞] (x k : ℤ) :
    ¬ ∀ A B : 𝒞, δ A = x → δ B = x → ¬ A ≅ₜ B → MValO A B = k := by
  intro h
  obtain ⟨A, hA⟩ := prop4_delta_sobreyectiva (𝒞 := 𝒞) x
  obtain ⟨B₁, hB₁, hn₁, hM₁⟩ := espectroM A (y := x + 1) (by omega)
  obtain ⟨B₂, hB₂, hn₂, hM₂⟩ := espectroM A (y := x + 2) (by omega)
  have h1 := h A B₁ hA (hB₁.trans hA) hn₁
  have h2 := h A B₂ hA (hB₂.trans hA) hn₂
  omega

/-- **§18: la clase `m(x,k)` es vacía** (con Ax4; aun exigiendo solo pares no congruentes). -/
theorem no_hay_mxk [Ax2O 𝒞] [Ax3O 𝒞] [ModularO 𝒞] (x k : ℤ) :
    ¬ ∀ A B : 𝒞, δ A = x → δ B = x → ¬ A ≅ₜ B → mExiste A B ∧ mVal A B = k := by
  intro h
  obtain ⟨A, hA⟩ := prop4_delta_sobreyectiva (𝒞 := 𝒞) x
  obtain ⟨B₁, hB₁, hn₁, hM₁⟩ := espectroM A (y := x + 1) (by omega)
  obtain ⟨B₂, hB₂, hn₂, hM₂⟩ := espectroM A (y := x + 2) (by omega)
  obtain ⟨hm₁, hk₁⟩ := h A B₁ hA (hB₁.trans hA) hn₁
  obtain ⟨hm₂, hk₂⟩ := h A B₂ hA (hB₂.trans hA) hn₂
  have e1 := ModularO.modular A B₁ hm₁
  have e2 := ModularO.modular A B₂ hm₂
  omega

end EstructuraConglomerado

/-! ## §19. Conjuntos linealizables (sin axiomas de conglomerado) -/

namespace Linealizable

/-- **Def. 19** `σ` es linealizable con rayos `r`. -/
def Lin {σ : Type*} (r : σ → Set σ) : Prop :=
  ∀ X Y : σ, (Y ∈ r X → r Y ⊆ r X) ∧ (Y ∉ r X → r X ⊂ r Y)

variable {σ : Type*} {r : σ → Set σ}

/-- **Proposición 115.a** (vale igual): `X ∈ r(X)`. -/
theorem prop115a (h : Lin r) (X : σ) : X ∈ r X := by
  by_contra hX
  exact (h X X).2 hX |>.ne rfl

/-- **Proposición 117** (vale igual): tricotomía. -/
theorem prop117 (h : Lin r) (X Y : σ) : r X = r Y ∨ r X ⊂ r Y ∨ r Y ⊂ r X := by
  by_cases hY : Y ∈ r X
  · rcases ((h X Y).1 hY).eq_or_ssubset with e | s
    · exact Or.inl e.symm
    · exact Or.inr (Or.inr s)
  · exact Or.inr (Or.inl ((h X Y).2 hY))

/-- **Caracterización** (prueba nueva): `r` es un sistema de rayos si y solo si
`r(X) = {Y : r(Y) ⊆ r(X)}` y la relación `r(Y) ⊆ r(X)` es total; es decir, un preorden total
y sus segmentos iniciales. -/
theorem lin_iff : Lin r ↔ (∀ X Y, Y ∈ r X ↔ r Y ⊆ r X) ∧ ∀ X Y, r X ⊆ r Y ∨ r Y ⊆ r X := by
  constructor
  · intro h
    refine ⟨fun X Y => ⟨(h X Y).1, fun hs => hs (prop115a h Y)⟩, fun X Y => ?_⟩
    rcases prop117 h X Y with e | s | s
    · exact Or.inl e.le
    · exact Or.inl s.subset
    · exact Or.inr s.subset
  · rintro ⟨h1, h2⟩ X Y
    refine ⟨(h1 X Y).1, fun hY => ?_⟩
    have hn : ¬ r Y ⊆ r X := fun hs => hY ((h1 X Y).2 hs)
    exact (h2 X Y).resolve_right hn |>.ssubset_of_not_subset hn

/-- Todo conjunto es linealizable con el rayo trivial `r(X) = σ`: la definición no restringe
a `σ`; el contenido está en la elección de `r`. -/
theorem lin_trivial : Lin (fun _ : σ => (Set.univ : Set σ)) :=
  fun _ _ => ⟨fun _ => le_rfl, fun h => absurd (Set.mem_univ _) h⟩

end Linealizable

end Dimz

import Consolidado.Sistema
import Ax3Debil.Equivalencia

/-!
# Morfismos entre conglomerados: nociones y primeras propiedades

Sean `𝒞` y `𝒜` estructuras de conglomerado y `φ : 𝒞 → 𝒜`.

* `EsT φ`: relación-T, `A t B ⟹ φA t φB`.
* `EsC φ`: c-función, `A ≅ B ⟹ φA ≅ φB`.
* `CIny φ`: c-inyectiva, `φA ≅ φB ⟹ A ≅ B`. `CSobre φ`: sobreyectiva módulo `≅`.
* `EsPdim φ`: conserva el nivel. `Traslada φ s`: `δ(φA) = δA + s`.
* `Mono φ`: `A u B ⟹ φA u φB`. `Refleja φ`: `φA u φB ⟹ A u B`.
* `Incrustacion φ`: relación-T y c-función c-inyectiva.

Todo vale en niveles de todo `ℤ`.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz.Morfismos

open Conglomerado EstructuraConglomerado

variable {𝒞 𝒜 ℬ : Type*} [EstructuraConglomerado 𝒞] [EstructuraConglomerado 𝒜]
  [EstructuraConglomerado ℬ]

/-- Relación-T que es función. -/
def EsT (φ : 𝒞 → 𝒜) : Prop := ∀ A B, t A B → t (φ A) (φ B)
/-- c-función (dada por una función; ver `CFuncion.lean` para la forma relacional). -/
def EsC (φ : 𝒞 → 𝒜) : Prop := ∀ A B, A ≅ₜ B → φ A ≅ₜ φ B
/-- c-función inyectiva. -/
def CIny (φ : 𝒞 → 𝒜) : Prop := ∀ A B, φ A ≅ₜ φ B → A ≅ₜ B
/-- Sobreyectiva módulo `≅`. -/
def CSobre (φ : 𝒞 → 𝒜) : Prop := ∀ X, ∃ A, φ A ≅ₜ X
/-- p-dim / p-morfismo: conserva el nivel. -/
def EsPdim (φ : 𝒞 → 𝒜) : Prop := ∀ A, δ (φ A) = δ A
/-- t-dim con `f(x) = x + s`. -/
def Traslada (φ : 𝒞 → 𝒜) (s : ℤ) : Prop := ∀ A, δ (φ A) = δ A + s
/-- Conserva `u`. -/
def Mono (φ : 𝒞 → 𝒜) : Prop := ∀ A B, A ≤ᵤ B → φ A ≤ᵤ φ B
/-- Refleja `u`. -/
def Refleja (φ : 𝒞 → 𝒜) : Prop := ∀ A B, φ A ≤ᵤ φ B → A ≤ᵤ B

/-! ## Composición e identidad -/

theorem EsT.comp {φ : 𝒞 → 𝒜} {ψ : 𝒜 → ℬ} (h : EsT φ) (k : EsT ψ) : EsT (ψ ∘ φ) :=
  fun _ _ e => k _ _ (h _ _ e)
theorem EsC.comp {φ : 𝒞 → 𝒜} {ψ : 𝒜 → ℬ} (h : EsC φ) (k : EsC ψ) : EsC (ψ ∘ φ) :=
  fun _ _ e => k _ _ (h _ _ e)
theorem CIny.comp {φ : 𝒞 → 𝒜} {ψ : 𝒜 → ℬ} (h : CIny φ) (k : CIny ψ) : CIny (ψ ∘ φ) :=
  fun _ _ e => h _ _ (k _ _ e)
theorem Traslada.comp {φ : 𝒞 → 𝒜} {ψ : 𝒜 → ℬ} {s r : ℤ} (h : Traslada φ s) (k : Traslada ψ r) :
    Traslada (ψ ∘ φ) (s + r) := fun A => by
  show δ (ψ (φ A)) = _
  rw [k, h]; ring
theorem CSobre.comp {φ : 𝒞 → 𝒜} {ψ : 𝒜 → ℬ} (h : CSobre φ) (hc : EsC ψ) (k : CSobre ψ) :
    CSobre (ψ ∘ φ) := fun Z => by
  obtain ⟨X, hX⟩ := k Z
  obtain ⟨A, hA⟩ := h X
  exact ⟨A, (hc _ _ hA).trans hX⟩
theorem id_todo : EsT (id : 𝒞 → 𝒞) ∧ EsC (id : 𝒞 → 𝒞) ∧ CIny (id : 𝒞 → 𝒞) ∧
    CSobre (id : 𝒞 → 𝒞) ∧ Traslada (id : 𝒞 → 𝒞) 0 :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun X => ⟨X, cong_refl X⟩, fun A => by simp⟩

/-! ## Relaciones-T: el nivel -/

/-- **Una relación-T sube un nivel**: `A t B ⟹ γ(φB) = γ(φA) + 1`. -/
theorem EsT.nivel {φ : 𝒞 → 𝒜} (h : EsT φ) {A B : 𝒞} (e : t A B) : δ (φ B) = δ (φ A) + 1 :=
  D0 _ _ (h _ _ e)

/-- En el otro sentido, `γ(φA) = γ(φB) + 1`, no vale nunca. -/
theorem EsT.nivel_al_reves_falla {φ : 𝒞 → 𝒜} (h : EsT φ) {A B : 𝒞} (e : t A B) :
    ¬ δ (φ A) = δ (φ B) + 1 := by have := h.nivel e; omega

/-- Objetos congruentes van al mismo nivel (aunque la relación-T no respete `≅`). -/
theorem EsT.nivel_cong {φ : 𝒞 → 𝒜} (h : EsT φ) {A B : 𝒞} (e : A ≅ₜ B) : δ (φ A) = δ (φ B) := by
  obtain ⟨-, C, -, hC⟩ := D1 A
  have h1 := h.nivel hC
  have h2 := h.nivel (e.t_izq hC)
  omega

/-- A lo largo de una cadena `u`, una relación-T sube los mismos niveles que `δ`. -/
theorem EsT.nivel_u {φ : 𝒞 → 𝒜} (h : EsT φ) {A B : 𝒞} (e : A ≤ᵤ B) :
    δ (φ B) - δ (φ A) = δ B - δ A := by
  obtain ⟨hle, D, -, hA, hB, hs⟩ := e
  have key : ∀ n : ℕ, δ A + n ≤ δ B → δ (φ (D (δ A + n))) = δ (φ (D (δ A))) + n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      push_cast at hn
      have h1 := h.nivel (hs (δ A + n) (by omega) (by omega))
      have h2 := ih (by omega)
      push_cast
      rw [show δ A + ((n : ℤ) + 1) = δ A + n + 1 by ring]
      omega
  have h1 := key (δ B - δ A).toNat (by omega)
  rw [show δ A + ((δ B - δ A).toNat : ℤ) = δ B by omega] at h1
  have h2 := h.nivel_cong hA
  have h3 := h.nivel_cong hB
  omega

/-- **Toda relación-T entre conglomerados con cotas superiores comunes es t-dim con
`f(x) = x + s`**: mueve todos los niveles lo mismo. -/
theorem EsT.traslada {φ : 𝒞 → 𝒜} (h : EsT φ) (hc : ∀ A B : 𝒞, (orbSup2 A B).Nonempty) :
    ∃ s, Traslada φ s := by
  obtain ⟨A⟩ := (no_vacio : Nonempty 𝒞)
  refine ⟨δ (φ A) - δ A, fun B => ?_⟩
  obtain ⟨C, hC⟩ := hc A B
  obtain ⟨h1, h2⟩ := mem_orbSup2.1 hC
  have := h.nivel_u h1
  have := h.nivel_u h2
  omega

/-- Si un par `(φ, f)` es t-dim y `φ` es relación-T, `f(x) = f(0) + x`: las traslaciones son las
únicas transformaciones de nivel que admiten una relación-T. -/
theorem tdim_de_T {φ : 𝒞 → 𝒜} (h : EsT φ) {f : ℤ → ℤ} (hf : ∀ A, δ (φ A) = f (δ A)) (x : ℤ) :
    f x = f 0 + x := by
  have paso : ∀ y, f (y + 1) = f y + 1 := by
    intro y
    obtain ⟨A, hA⟩ := prop4_delta_sobreyectiva (𝒞 := 𝒞) y
    obtain ⟨⟨B, hB, e⟩, -⟩ := D1 A
    have := h.nivel e
    rw [hf, hf, hB, hA] at this
    exact this
  induction x using Int.induction_on with
  | zero => simp
  | succ n ih => rw [paso, ih]; ring
  | pred n ih => have := paso (-n - 1); rw [sub_add_cancel, ih] at this; omega

/-! ## Relaciones-T, `u` y `≅` -/

/-- **Con Ax1 en el dominio, una relación-T conserva `u` entre niveles distintos.** -/
theorem EsT.u_estricta [Ax1 𝒞] {φ : 𝒞 → 𝒜} (h : EsT φ) {A B : 𝒞} (e : A ≤ᵤ B)
    (hlt : δ A < δ B) : φ A ≤ᵤ φ B := by
  obtain ⟨hle, D, hD, hA, hB, hs⟩ := e
  have hA1 : t A (D (δ A + 1)) :=
    prop9a (by rw [hD _ (by omega) (by omega)]) (hs (δ A) le_rfl hlt) hA.symm
  have key : ∀ n : ℕ, δ A + 1 + n ≤ δ B → φ A ≤ᵤ φ (D (δ A + 1 + n)) := by
    intro n
    induction n with
    | zero => intro _; simpa using prop13a (h _ _ hA1)
    | succ n ih =>
      intro hn
      push_cast at hn
      have h1 := prop13a (h _ _ (hs (δ A + 1 + n) (by omega) (by omega)))
      push_cast
      rw [show δ A + 1 + ((n : ℤ) + 1) = δ A + 1 + n + 1 by ring]
      exact prop15c (ih (by omega)) h1
  by_cases h1 : δ B = δ A + 1
  · have : t A B := by
      have := hB.t_izq (hs (δ B - 1) (by omega) (by omega) |> fun x => by simpa using x)
      rw [show δ B - 1 = δ A by omega] at this
      exact prop9a h1 this hA.symm
    exact prop13a (h _ _ this)
  · have h2 := key (δ B - δ A - 2).toNat (by omega)
    rw [show δ A + 1 + ((δ B - δ A - 2).toNat : ℤ) = δ B - 1 by omega] at h2
    have h3 : t (D (δ B - 1)) B := hB.t_izq (by simpa using hs (δ B - 1) (by omega) (by omega))
    exact prop15c h2 (prop13a (h _ _ h3))

/-- **Una relación-T (con Ax1 en el dominio) conserva `u` si y solo si es c-función.** -/
theorem EsT.mono_iff [Ax1 𝒞] {φ : 𝒞 → 𝒜} (h : EsT φ) : Mono φ ↔ EsC φ := by
  constructor
  · intro hm A B e
    exact prop13d.1 ⟨hm _ _ (prop13b e), hm _ _ (prop13b e.symm)⟩
  · intro hc A B e
    rcases (obs3_1 e).lt_or_eq with hlt | heq
    · exact h.u_estricta e hlt
    · exact prop13b (hc _ _ (prop13c.1 ⟨heq, e⟩))

/-- Sin Ax1, basta pedir además que sea c-función. -/
theorem EsT.mono {φ : 𝒞 → 𝒜} (h : EsT φ) (hc : EsC φ) : Mono φ := by
  intro A B e
  obtain ⟨hle, D, hD, hA, hB, hs⟩ := e
  have key : ∀ n : ℕ, δ A + n ≤ δ B → φ A ≤ᵤ φ (D (δ A + n)) := by
    intro n
    induction n with
    | zero => intro _; simpa using prop13b (hc _ _ hA.symm)
    | succ n ih =>
      intro hn
      push_cast at hn
      have h1 := prop13a (h _ _ (hs (δ A + n) (by omega) (by omega)))
      push_cast
      rw [show δ A + ((n : ℤ) + 1) = δ A + n + 1 by ring]
      exact prop15c (ih (by omega)) h1
  have h2 := key (δ B - δ A).toNat (by omega)
  rw [show δ A + ((δ B - δ A).toNat : ℤ) = δ B by omega] at h2
  exact prop14b h2 (hc _ _ hB)

/-- Conservar `u` obliga a respetar `≅`. -/
theorem Mono.esC {φ : 𝒞 → 𝒜} (h : Mono φ) : EsC φ :=
  fun _ _ e => prop13d.1 ⟨h _ _ (prop13b e), h _ _ (prop13b e.symm)⟩

/-- Reflejar `u` obliga a ser c-inyectiva. -/
theorem Refleja.cIny {φ : 𝒞 → 𝒜} (h : Refleja φ) : CIny φ :=
  fun _ _ e => prop13d.1 ⟨h _ _ (prop13b e), h _ _ (prop13b e.symm)⟩

/-- **Con Ax1 en la meta**: conservar `u` y trasladar el nivel es lo mismo que ser relación-T y
c-función (con traslación de nivel). -/
theorem t_de_mono [Ax1 𝒜] {φ : 𝒞 → 𝒜} (h : Mono φ) {s : ℤ} (hs : Traslada φ s) : EsT φ := by
  intro A B e
  have := D0 _ _ e
  exact (prop13_nota (by rw [hs, hs]; omega)).1 (h _ _ (prop13a e))

/-- Una relación-T que es c-función conserva la existencia de `m` y no baja su nivel; `M` no sube:
`m(φA,φB) ≥ m(A,B) + s` y `M(φA,φB) ≤ M(A,B) + s`. -/
theorem desigualdades [Ax2O 𝒞] {φ : 𝒞 → 𝒜} (h : Mono φ) {s : ℤ} (hs : Traslada φ s) (A B : 𝒞) :
    MValO (φ A) (φ B) ≤ MValO A B + s ∧
      (mExiste A B → mExiste (φ A) (φ B) ∧ mVal A B + s ≤ mVal (φ A) (φ B)) := by
  constructor
  · obtain ⟨E, hE⟩ := sup_of_ax2O A B
    rw [MValO_of_sup hE, ← hs]
    exact MValO_le (h _ _ hE.1) (h _ _ hE.2.1)
  · intro hm
    obtain ⟨I, hI⟩ := inf_of_ax2O hm
    rw [mVal_of_inf hI, ← hs]
    exact le_mVal (h _ _ hI.1) (h _ _ hI.2.1)

end Dimz.Morfismos

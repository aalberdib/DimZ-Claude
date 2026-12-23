import NoEuclidiana.KleinFondo
import FondosInternos.Puntos

/-!
# El subespacio oculto de un fondo no degenerado en `LinΩ`

Para todo cuerpo `K`, toda región `Ω ≠ ∅` y todo nivel `n ∈ ℤ`:

* `dicotomia`, `estrella` (álgebra lineal relativa): tres subespacios de dimensión relativa
  `n + 1` que se cortan dos a dos en dimensión `≥ n` y no están en un mismo `n + 2` contienen
  todos al mismo subespacio `S` de dimensión `n`, y todo otro que corte a los tres en dimensión
  `≥ n` también lo contiene.
* `estrella_fondo`: todo fondo no degenerado de `LinΩ` tiene un **subespacio oculto**
  `S = p ∩ q` (dimensión relativa `n`) contenido en todos sus objetos, el mismo para cualquier
  par de puntos distintos (`oculto_unico`).
* `ideal_iff_oculto`: el fondo es ideal si y solo si `S` no es objeto del modelo.
* `fondoOculto`, `fondo_sub_oculto`: los objetos que contienen a `S` forman un fondo que contiene
  al dado (el fondo máximo).
* `triangulo`, `triangulo_eq_oculto`: ese fondo máximo se describe **sin el modelo ambiente**:
  es el fondo generado por los objetos de nivel `n + 1` alineables con tres puntos no alineados.
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Dimz

namespace Sato

open Finsupp Module

variable {K : Type*} [Field K]

section Lineal

variable {X Y : Submodule K (ℤ →₀ K)}

theorem csup (hX : Conm X) (hY : Conm Y) : Conm (X ⊔ Y) := by
  obtain ⟨a, b, -, h1, h2⟩ := ventana2 hX hY
  exact ⟨a, b, h1.sup h2⟩

theorem cinf (hX : Conm X) (hY : Conm Y) : Conm (X ⊓ Y) := by
  obtain ⟨a, b, -, h1, h2⟩ := ventana2 hX hY
  exact ⟨a, b, h1.inf h2⟩

theorem dle (hX : Conm X) (hY : Conm Y) (h : X ≤ Y) : dimRel X ≤ dimRel Y := by
  obtain ⟨a, b, -, h1, h2⟩ := ventana2 hX hY
  exact dimRel_le h1 h2 h

theorem dlt (hX : Conm X) (hY : Conm Y) (h : X < Y) : dimRel X < dimRel Y := by
  obtain ⟨a, b, -, h1, h2⟩ := ventana2 hX hY
  exact dimRel_lt h1 h2 h

theorem deq (hX : Conm X) (hY : Conm Y) (h : X ≤ Y) (hd : dimRel Y ≤ dimRel X) : X = Y := by
  by_contra hne
  have := dlt hX hY (lt_of_le_of_ne h hne)
  omega

theorem dmod (hX : Conm X) (hY : Conm Y) :
    dimRel (X ⊔ Y) + dimRel (X ⊓ Y) = dimRel X + dimRel Y := by
  obtain ⟨a, b, -, h1, h2⟩ := ventana2 hX hY
  exact dimRel_modular h1 h2

/-- Dos subespacios distintos de dimensión `n + 1` se cortan en dimensión `≤ n`. -/
theorem inf_le_n {n : ℤ} {p q : Submodule K (ℤ →₀ K)} (cp : Conm p) (cq : Conm q)
    (dp : dimRel p = n + 1) (dq : dimRel q = n + 1) (hpq : p ≠ q) : dimRel (p ⊓ q) ≤ n := by
  have hlt : p ⊓ q < p := lt_of_le_of_ne inf_le_left fun h =>
    hpq (deq cp cq (inf_eq_left.1 h) (by omega))
  have := dlt (cinf cp cq) cp hlt
  omega

/-- **Dicotomía**: si `s` corta en dimensión `≥ n` a dos subespacios distintos `p`, `q` de
dimensión `n + 1` (que se cortan en dimensión `≥ n`), entonces `s` contiene a `p ∩ q` o está
dentro de `p + q`. -/
theorem dicotomia {n : ℤ} {p q s : Submodule K (ℤ →₀ K)} (cp : Conm p) (cq : Conm q) (cs : Conm s)
    (dp : dimRel p = n + 1) (dq : dimRel q = n + 1) (ds : dimRel s = n + 1) (hpq : p ≠ q)
    (hsp : n ≤ dimRel (s ⊓ p)) (hsq : n ≤ dimRel (s ⊓ q)) (hpq' : n ≤ dimRel (p ⊓ q)) :
    p ⊓ q ≤ s ∨ s ≤ p ⊔ q := by
  by_cases hS : p ⊓ q ≤ s
  · exact Or.inl hS
  right
  have cS := cinf cp cq
  have cT := cinf cs cp
  have hSn : dimRel (p ⊓ q) = n := by have := inf_le_n cp cq dp dq hpq; omega
  have hTp : s ⊓ p < p := lt_of_le_of_ne inf_le_right fun h =>
    hS (inf_le_left.trans (inf_eq_right.1 h))
  have hTn : dimRel (s ⊓ p) = n := by have := dlt cT cp hTp; omega
  have hST : ¬ p ⊓ q ≤ s ⊓ p := fun h => hS (h.trans inf_le_left)
  have hlt : s ⊓ p < s ⊓ p ⊔ p ⊓ q := lt_of_le_of_ne le_sup_left fun h =>
    hST (h ▸ le_sup_right)
  have hd := dlt cT (csup cT cS) hlt
  have hTS : s ⊓ p ⊔ p ⊓ q = p :=
    deq (csup cT cS) cp (sup_le inf_le_right inf_le_left) (by omega)
  have hp : p ≤ s ⊔ q := by
    rw [← hTS]
    exact sup_le (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_right)
  have m1 := dmod cp cq
  have m2 := dmod cs cq
  have hpqs : p ⊔ q = s ⊔ q :=
    deq (csup cp cq) (csup cs cq) (sup_le hp le_sup_right) (by omega)
  rw [hpqs]
  exact le_sup_left

/-- **Estrella**: si `p, q, r` (dimensión `n + 1`) se cortan dos a dos en dimensión `≥ n` y `r`
no está en `p + q`, todo `s` de dimensión `n + 1` que corta a los tres en dimensión `≥ n`
contiene a `p ∩ q`. -/
theorem estrella {n : ℤ} {p q r s : Submodule K (ℤ →₀ K)} (cp : Conm p) (cq : Conm q)
    (cr : Conm r) (cs : Conm s) (dp : dimRel p = n + 1) (dq : dimRel q = n + 1)
    (dr : dimRel r = n + 1) (ds : dimRel s = n + 1) (hpq : p ≠ q) (hnc : ¬ r ≤ p ⊔ q)
    (hpq' : n ≤ dimRel (p ⊓ q)) (hrp : n ≤ dimRel (r ⊓ p)) (hrq : n ≤ dimRel (r ⊓ q))
    (hsp : n ≤ dimRel (s ⊓ p)) (hsq : n ≤ dimRel (s ⊓ q)) (hsr : n ≤ dimRel (s ⊓ r)) :
    p ⊓ q ≤ s := by
  have hSr : p ⊓ q ≤ r := (dicotomia cp cq cr dp dq dr hpq hrp hrq hpq').resolve_right hnc
  have hpr : p ≠ r := fun h => hnc (h ▸ le_sup_left)
  have hpr' : n ≤ dimRel (p ⊓ r) := by rw [inf_comm]; exact hrp
  rcases dicotomia cp cq cs dp dq ds hpq hsp hsq hpq' with h | h
  · exact h
  rcases dicotomia cp cr cs dp dr ds hpr hsp hsr hpr' with h' | h'
  · exact (le_inf inf_le_left hSr).trans h'
  -- `s ⊆ (p + q) ∩ (p + r) = p`
  have hprn : dimRel (p ⊓ r) = n := by have := inf_le_n cp cr dp dr hpr; omega
  have m1 := dmod cp cq
  have m2 := dmod cp cr
  have hSn : dimRel (p ⊓ q) = n := by have := inf_le_n cp cq dp dq hpq; omega
  have cA := csup cp cq
  have cB := csup cp cr
  have hlt : (p ⊔ q) ⊓ (p ⊔ r) < p ⊔ q := lt_of_le_of_ne inf_le_left fun he => by
    have hle : p ⊔ q ≤ p ⊔ r := inf_eq_left.1 he
    have := deq cA cB hle (by omega)
    exact hnc (this ▸ le_sup_right)
  have d1 := dlt (cinf cA cB) cA hlt
  have hP : p = (p ⊔ q) ⊓ (p ⊔ r) := deq cp (cinf cA cB) (le_inf le_sup_left le_sup_left) (by omega)
  have hsP : s ≤ p := hP ▸ le_inf h h'
  have : s = p := deq cs cp hsP (by omega)
  rw [this]
  exact inf_le_left

end Lineal

/-! ## En el modelo `LinΩ` -/

open Conglomerado EstructuraConglomerado

variable {Ω : Set (ℤ →₀ K)} [Fact Ω.Nonempty]

theorem mu_lin (X Y : LinOmega K Ω) : infimoIdeal X Y = dimRel (X.1 ⊓ Y.1) :=
  RedGraduada.infimoIdeal_eq_mu X Y

theorem delta_lin (X : LinOmega K Ω) : δ X = dimRel X.1 := rfl

theorem u_lin {X Y : LinOmega K Ω} : X ≤ᵤ Y ↔ X.1 ≤ Y.1 := RedGraduada.u_iff

theorem cong_lin {X Y : LinOmega K Ω} : X ≅ₜ Y ↔ X.1 = Y.1 :=
  RedGraduada.cong_iff.trans Subtype.ext_iff

theorem arriba_lin (X Y : LinOmega K Ω) : (X ⇧ Y).1 = X.1 ⊔ Y.1 := by
  obtain ⟨-, hX, hY⟩ := arriba_specO X Y
  have h1 : X ⇧ Y ≤ X ⊔ Y :=
    RedGraduada.u_iff.1 (prop34aO (RedGraduada.u_iff.2 le_sup_left) (RedGraduada.u_iff.2 le_sup_right))
  have h2 : X ⊔ Y ≤ X ⇧ Y := sup_le (RedGraduada.u_iff.1 hX) (RedGraduada.u_iff.1 hY)
  rw [le_antisymm h1 h2]
  rfl

/-- La compatibilidad de un fondo, leída en `LinΩ`. -/
theorem compat {F : Fondo (LinOmega K Ω)} {X Y : LinOmega K Ω} (hX : X ∈ F.sobre)
    (hY : Y ∈ F.sobre) : F.nivel ≤ dimRel (X.1 ⊓ Y.1) := by
  rw [← mu_lin]; exact F.mu_ge hX hY

/-- **El subespacio oculto**: en un fondo no degenerado de `LinΩ`, con puntos `p ≠ q` y `r` fuera
de la recta `p ⇧ q`, el subespacio `S = p ∩ q` tiene dimensión relativa igual al nivel del fondo
y está contenido en todos los objetos del fondo. -/
theorem estrella_fondo (F : Fondo (LinOmega K Ω)) {p q r : LinOmega K Ω}
    (hp : F.Punto p) (hq : F.Punto q) (hr : F.Punto r) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q) :
    dimRel (p.1 ⊓ q.1) = F.nivel ∧ ∀ X ∈ F.sobre, p.1 ⊓ q.1 ≤ X.1 := by
  have hne : p.1 ≠ q.1 := fun h => hpq (cong_lin.2 h)
  have hnc' : ¬ r.1 ≤ p.1 ⊔ q.1 := fun h => hnc (u_lin.2 (by rw [arriba_lin]; exact h))
  have dp : dimRel p.1 = F.nivel + 1 := hp.2
  have dq : dimRel q.1 = F.nivel + 1 := hq.2
  have dr : dimRel r.1 = F.nivel + 1 := hr.2
  refine ⟨by have := inf_le_n p.2.1 q.2.1 dp dq hne; have := compat hp.1 hq.1; omega, ?_⟩
  intro X hX
  obtain ⟨s, hsF, hsδ, hsX⟩ := F.punto_bajo hX
  have h := estrella p.2.1 q.2.1 r.2.1 s.2.1 dp dq dr hsδ hne hnc' (compat hp.1 hq.1)
    (compat hr.1 hp.1) (compat hr.1 hq.1) (compat hsF hp.1) (compat hsF hq.1) (compat hsF hr.1)
  exact h.trans (u_lin.1 hsX)

/-- **Unicidad del subespacio oculto**: dos pares de puntos distintos de un fondo no degenerado
dan el mismo `S`. -/
theorem oculto_unico (F : Fondo (LinOmega K Ω)) {p q r p' q' : LinOmega K Ω}
    (hp : F.Punto p) (hq : F.Punto q) (hr : F.Punto r) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q)
    (hp' : F.Punto p') (hq' : F.Punto q') (hpq' : ¬ p' ≅ₜ q') : p'.1 ⊓ q'.1 = p.1 ⊓ q.1 := by
  obtain ⟨d, h⟩ := estrella_fondo F hp hq hr hpq hnc
  have hne : p'.1 ≠ q'.1 := fun e => hpq' (cong_lin.2 e)
  have := inf_le_n p'.2.1 q'.2.1 hp'.2 hq'.2 hne
  exact (deq (cinf p.2.1 q.2.1) (cinf p'.2.1 q'.2.1) (le_inf (h p' hp'.1) (h q' hq'.1))
    (by omega)).symm

/-- **Ideal si y solo si el subespacio oculto no es objeto.** -/
theorem ideal_iff_oculto (F : Fondo (LinOmega K Ω)) {p q r : LinOmega K Ω}
    (hp : F.Punto p) (hq : F.Punto q) (hr : F.Punto r) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q) :
    F.Ideal ↔ ¬ EsOmega Ω (p.1 ⊓ q.1) := by
  constructor
  · intro hI hE
    exact hI ⟨⟨_, hE⟩, fun X hX => u_lin.2 ((estrella_fondo F hp hq hr hpq hnc).2 X hX)⟩
  · rintro hn ⟨o, ho⟩
    apply hn
    have h1 := u_lin.1 (ho p hp.1)
    have h2 := u_lin.1 (ho q hq.1)
    obtain ⟨f, hf, hfΩ⟩ := o.2.2
    exact ⟨cinf p.2.1 q.2.1, f, le_inf h1 h2 hf, hfΩ⟩

/-- **Un punto sobre `S`**: si `W` contiene a `S` y a un vector `v ∈ Ω` fuera de `S`, entonces
`S + ⟨v⟩` es un objeto de dimensión `dim S + 1` dentro de `W`. -/
theorem punto_sobre {S : Submodule K (ℤ →₀ K)} (cS : Conm S) {W : LinOmega K Ω} {v : ℤ →₀ K}
    (hvW : v ∈ W.1) (hvΩ : v ∈ Ω) (hvS : v ∉ S) :
    ∃ s : LinOmega K Ω, s.1 = S ⊔ K ∙ v ∧ dimRel s.1 = dimRel S + 1 := by
  obtain ⟨a₀, b, -, hS, hWv⟩ := ventana2 cS W.2.1
  obtain ⟨a', ha', -, hvd⟩ := ventana_vec hWv hvW
  obtain ⟨hvp, hd⟩ := paso (hS.ext ha' le_rfl) hvd hvS
  exact ⟨⟨S ⊔ K ∙ v, ⟨a', b, hvp⟩, v,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), hvΩ⟩, rfl, hd⟩

/-- **El fondo de un subespacio oculto**: si `S` es conmensurable y no es objeto (no tiene
vectores de `Ω`), los objetos que contienen a `S` forman un fondo de nivel `dim S`. -/
noncomputable def fondoOculto {S : Submodule K (ℤ →₀ K)} (cS : Conm S) (hS : ¬ EsOmega Ω S) :
    Fondo (LinOmega K Ω) where
  sobre := {W | S ≤ W.1}
  nivel := dimRel S
  arriba := fun {_ _} hX hXY => by
    simp only [Set.mem_setOf_eq] at hX ⊢
    exact hX.trans (u_lin.1 hXY)
  encima := by
    intro X hX
    simp only [Set.mem_setOf_eq] at hX
    have hlt : S < X.1 := lt_of_le_of_ne hX fun h => by
      obtain ⟨g, hg, hgΩ⟩ := X.2.2
      exact hS ⟨cS, g, h ▸ hg, hgΩ⟩
    have := dlt cS X.2.1 hlt
    show dimRel S + 1 ≤ dimRel X.1
    omega
  mu_ge := by
    intro X Y hX hY
    simp only [Set.mem_setOf_eq] at hX hY
    rw [mu_lin]
    exact dle cS (cinf X.2.1 Y.2.1) (le_inf hX hY)
  punto_bajo := by
    intro X hX
    simp only [Set.mem_setOf_eq] at hX ⊢
    obtain ⟨v, hvX, hvΩ⟩ := X.2.2
    have hvS : v ∉ S := fun h => hS ⟨cS, v, h, hvΩ⟩
    obtain ⟨s, hs, hd⟩ := punto_sobre cS hvX hvΩ hvS
    refine ⟨s, by rw [hs]; exact le_sup_left, hd, u_lin.2 ?_⟩
    rw [hs]
    exact sup_le hX ((Submodule.span_singleton_le_iff_mem _ _).2 hvX)

theorem mem_fondoOculto {S : Submodule K (ℤ →₀ K)} (cS : Conm S) (hS : ¬ EsOmega Ω S)
    {W : LinOmega K Ω} : W ∈ (fondoOculto cS hS).sobre ↔ S ≤ W.1 := Iff.rfl

/-- **Todo fondo ideal no degenerado está dentro del fondo de su subespacio oculto.** -/
theorem fondo_sub_oculto (F : Fondo (LinOmega K Ω)) {p q r : LinOmega K Ω}
    (hp : F.Punto p) (hq : F.Punto q) (hr : F.Punto r) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q)
    (hI : F.Ideal) :
    (fondoOculto (cinf p.2.1 q.2.1) ((ideal_iff_oculto F hp hq hr hpq hnc).1 hI)).nivel = F.nivel ∧
      F.sobre ⊆ (fondoOculto (cinf p.2.1 q.2.1) ((ideal_iff_oculto F hp hq hr hpq hnc).1 hI)).sobre :=
  ⟨(estrella_fondo F hp hq hr hpq hnc).1, fun X hX => (estrella_fondo F hp hq hr hpq hnc).2 X hX⟩

/-! ## El fondo máximo descrito sin el modelo ambiente -/

/-- Los objetos de nivel `n + 1` alineables (sobre `n`) con `p`, `q` y `r`. Solo usa `u` y el
nivel. -/
noncomputable def ptsTriangulo (n : ℤ) (p q r : LinOmega K Ω) : Set (LinOmega K Ω) := ptsTri n p q r

theorem alin_iff {n : ℤ} {X Y : LinOmega K Ω} (hX : δ X = n + 1) (hY : δ Y = n + 1) :
    Alineables n X Y ↔ n ≤ dimRel (X.1 ⊓ Y.1) := by
  rw [alineables_iff_mu hX hY, mu_lin]

/-- En `LinΩ`, si `p, q, r` son tres puntos alineables dos a dos y no alineados, los objetos
alineables con los tres son alineables entre sí: forman una familia de puntos. -/
noncomputable def triangulo {n : ℤ} {p q r : LinOmega K Ω} (dp : δ p = n + 1) (dq : δ q = n + 1)
    (dr : δ r = n + 1) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q) (apq : Alineables n p q)
    (apr : Alineables n p r) (aqr : Alineables n q r) : FamiliaPuntos (LinOmega K Ω) where
  pts := ptsTriangulo n p q r
  nivel := n
  nivel_pts := fun hs => hs.1
  alin := by
    rintro s s' ⟨ds, asp, asq, asr⟩ ⟨ds', asp', asq', asr'⟩
    have hne : p.1 ≠ q.1 := fun h => hpq (cong_lin.2 h)
    have hnc' : ¬ r.1 ≤ p.1 ⊔ q.1 := fun h => hnc (u_lin.2 (by rw [arriba_lin]; exact h))
    have key : ∀ t : LinOmega K Ω, δ t = n + 1 → Alineables n t p → Alineables n t q →
        Alineables n t r → p.1 ⊓ q.1 ≤ t.1 := by
      intro t dt atp atq atr
      exact estrella p.2.1 q.2.1 r.2.1 t.2.1 dp dq dr dt hne hnc' ((alin_iff dp dq).1 apq)
        ((alin_iff dr dp).1 (alineables_symm apr)) ((alin_iff dr dq).1 (alineables_symm aqr))
        ((alin_iff dt dp).1 atp) ((alin_iff dt dq).1 atq) ((alin_iff dt dr).1 atr)
    have h1 := key s ds asp asq asr
    have h2 := key s' ds' asp' asq' asr'
    refine (alin_iff ds ds').2 ?_
    have := inf_le_n p.2.1 q.2.1 dp dq hne
    have hS : n ≤ dimRel (p.1 ⊓ q.1) := (alin_iff dp dq).1 apq
    exact hS.trans (dle (cinf p.2.1 q.2.1) (cinf s.2.1 s'.2.1) (le_inf h1 h2))

/-- **La propiedad del triángulo vale en toda la familia `LinΩ`.** -/
theorem trianguloCerrado_omega : TrianguloCerrado (LinOmega K Ω) :=
  fun _ _ _ _ dp dq dr hpq hnc apq apr aqr _ hs _ hs' =>
    (triangulo dp dq dr hpq hnc apq apr aqr).alin hs hs'

/-- **El fondo máximo, sin modelo ambiente**: en un fondo ideal no degenerado de `LinΩ`, el
fondo generado por los objetos alineables con tres puntos no alineados es exactamente el fondo
de los objetos que contienen al subespacio oculto. -/
theorem triangulo_eq_oculto (F : Fondo (LinOmega K Ω)) {p q r : LinOmega K Ω}
    (hp : F.Punto p) (hq : F.Punto q) (hr : F.Punto r) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q)
    (hI : F.Ideal) :
    (triangulo hp.2 hq.2 hr.2 hpq hnc
      ((F.puntos).alin hp hq) ((F.puntos).alin hp hr) ((F.puntos).alin hq hr)).fondo.sobre =
      (fondoOculto (cinf p.2.1 q.2.1) ((ideal_iff_oculto F hp hq hr hpq hnc).1 hI)).sobre := by
  have hS := (ideal_iff_oculto F hp hq hr hpq hnc).1 hI
  have hne : p.1 ≠ q.1 := fun h => hpq (cong_lin.2 h)
  have hnc' : ¬ r.1 ≤ p.1 ⊔ q.1 := fun h => hnc (u_lin.2 (by rw [arriba_lin]; exact h))
  obtain ⟨dS, -⟩ := estrella_fondo F hp hq hr hpq hnc
  have dp : dimRel p.1 = F.nivel + 1 := hp.2
  have dq : dimRel q.1 = F.nivel + 1 := hq.2
  have dr : dimRel r.1 = F.nivel + 1 := hr.2
  ext X
  rw [mem_fondoOculto, FamiliaPuntos.mem_fondo]
  constructor
  · rintro ⟨s, ⟨ds, asp, asq, asr⟩, hsX⟩
    have h := estrella p.2.1 q.2.1 r.2.1 s.2.1 dp dq dr ds hne hnc' (compat hp.1 hq.1)
      (compat hr.1 hp.1) (compat hr.1 hq.1) ((alin_iff ds hp.2).1 asp) ((alin_iff ds hq.2).1 asq)
      ((alin_iff ds hr.2).1 asr)
    exact h.trans (u_lin.1 hsX)
  · intro hX
    obtain ⟨v, hvX, hvΩ⟩ := X.2.2
    have hvS : v ∉ p.1 ⊓ q.1 := fun h => hS ⟨cinf p.2.1 q.2.1, v, h, hvΩ⟩
    obtain ⟨s, hs, hd⟩ := punto_sobre (cinf p.2.1 q.2.1) hvX hvΩ hvS
    have hSs : p.1 ⊓ q.1 ≤ s.1 := by rw [hs]; exact le_sup_left
    have ds : δ s = F.nivel + 1 := by rw [delta_lin, hd, dS]
    have ge : ∀ t : LinOmega K Ω, p.1 ⊓ q.1 ≤ t.1 → F.nivel ≤ dimRel (s.1 ⊓ t.1) := fun t ht =>
      dS ▸ dle (cinf p.2.1 q.2.1) (cinf s.2.1 t.2.1) (le_inf hSs ht)
    refine ⟨s, ⟨ds, (alin_iff ds hp.2).2 (ge p inf_le_left), (alin_iff ds hq.2).2 (ge q inf_le_right),
      (alin_iff ds hr.2).2 (ge r ((estrella_fondo F hp hq hr hpq hnc).2 r hr.1))⟩, u_lin.2 ?_⟩
    rw [hs]
    exact sup_le hX ((Submodule.span_singleton_le_iff_mem _ _).2 hvX)

end Sato

end Dimz

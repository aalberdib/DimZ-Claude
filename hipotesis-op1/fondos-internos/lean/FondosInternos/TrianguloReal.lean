import FondosInternos.SinParalelas

/-!
# La propiedad del triángulo para triángulos reales, en todo modelo

Sistema mínimo (Ax2, Ax4, Ax5), todo nivel `n ∈ ℤ`, sin envolvente ni modelo ambiente.

* `estrella_real`: si dos vértices `p, q` de un triángulo tienen una cota inferior común, el
  objeto `I = p ⇩ q` (nivel `n`) está debajo de todo objeto alineable con los tres vértices.
* `trianguloCerrado_real`: por eso la propiedad del triángulo vale para todo **triángulo real**.
* `ptsTri_real`, `maximo_real`: los objetos alineables con un triángulo real son los puntos
  encima de `I`, y todo fondo que contiene al triángulo está dentro del fondo real de `I`.
  `Fondo.real_maximo`: todo fondo real no degenerado está en un único fondo máximo, el de
  `p ⇩ q`, un objeto del modelo.
* `falla_en_un_plano`: si la propiedad del triángulo falla, falla en un triángulo
  **totalmente ideal** (ningún par de vértices tiene cota inferior común) y los cinco objetos
  `p, q, r, s, s'` están en un mismo plano `Π = (p ⇧ q) ⇧ r` de nivel `n + 3`, con `s ⇧ s' ≅ Π`.
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Dimz

open Conglomerado EstructuraConglomerado

namespace EstructuraConglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞] [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞]

/-- Dos objetos distintos de nivel `n + 1`, alineables, suben exactamente a `n + 2`. -/
theorem delta_sup_alin {n : ℤ} {x y : 𝒞} (hx : δ x = n + 1) (hy : δ y = n + 1)
    (h : Alineables n x y) (hne : ¬ x ≅ₜ y) : δ (x ⇧ y) = n + 2 := by
  have h1 := (arriba_specO x y).1
  have h2 := Fondo.M_gt (by rw [hx, hy]) hne
  obtain ⟨L, hxL, hyL, hL⟩ := h
  have h3 := MValO_le hxL hyL
  omega

/-- Las dos rectas `x ⇧ s` y `x ⇧ s'` generan a lo sumo un plano (nivel `≤ n + 3`). -/
theorem plano_le {n : ℤ} {x s s' : 𝒞} (hx : δ x = n + 1) (hs' : δ s' = n + 1)
    (a1 : Alineables n x s) (a2 : Alineables n x s') : δ ((x ⇧ s) ⇧ (x ⇧ s')) ≤ n + 3 := by
  obtain ⟨-, hx1, hs1⟩ := arriba_specO x s
  obtain ⟨hT, hxsT, hs'T⟩ := arriba_specO (x ⇧ s) s'
  have hle : (x ⇧ s) ⇧ (x ⇧ s') ≤ᵤ (x ⇧ s) ⇧ s' :=
    prop34aO hxsT (prop34aO (prop15c hx1 hxsT) hs'T)
  have hf := MValO_formula_mu (x ⇧ s) s'
  have hmu : n ≤ infimoIdeal (x ⇧ s) s' :=
    ((alineables_iff_mu hx hs').1 a2).trans (infimoIdeal_mono2 hx1 (prop15a s'))
  have hxs : δ (x ⇧ s) ≤ n + 2 := by
    obtain ⟨L, h1, h2, h3⟩ := a1
    rw [(arriba_specO x s).1]
    exact (MValO_le h1 h2).trans h3
  have := hle.1
  omega

/-- **Dos rectas que se cortan en `s`**: si dos rectas distintas `A`, `B` (nivel `n + 2`) tienen
debajo a `s` (nivel `n + 1`), generan a lo sumo un plano y tienen debajo a `I`, entonces `I`
está debajo de `s`. Usa el Ax4. -/
theorem bajo_de_dos_rectas {n : ℤ} {A B s I : 𝒞} (hA : δ A = n + 2) (hB : δ B = n + 2)
    (hne : ¬ A ≅ₜ B) (hs : δ s = n + 1) (hsA : s ≤ᵤ A) (hsB : s ≤ᵤ B) (hM : δ (A ⇧ B) ≤ n + 3)
    (hIA : I ≤ᵤ A) (hIB : I ≤ᵤ B) : I ≤ᵤ s := by
  have hm : mExiste A B := prop22cO hsA hsB
  have hmod := ModularO.modular A B hm
  have hMs := (arriba_specO A B).1
  obtain ⟨hd, hDA, hDB⟩ := abajo_specO hm
  have hle := mVal_leO hm
  have hsD : s ≤ᵤ A ⇩ B := prop34bO hm hsA hsB
  have hlt : mVal A B ≠ n + 2 := by
    intro h
    have c1 : A ⇩ B ≅ₜ A := cong_de_u_nivel hDA (by rw [hd, h, hA])
    have hAB : A ≤ᵤ B := prop15c (prop13b c1.symm) hDB
    exact hne (cong_de_u_nivel hAB (by rw [hA, hB]))
  have hval : δ (A ⇩ B) = n + 1 := by rw [hd]; omega
  have c2 : s ≅ₜ A ⇩ B := cong_de_u_nivel hsD (by rw [hs, hval])
  exact prop14b (prop34bO hm hIA hIB) c2.symm

/-- Si las rectas `s ⇧ x` y `s ⇧ y` coinciden, `x ⇧ y` es esa misma recta. -/
theorem colineal {n : ℤ} {x y s : 𝒞} (hx : δ x = n + 1) (hy : δ y = n + 1) (hs : δ s = n + 1)
    (hxy : ¬ x ≅ₜ y) (axy : Alineables n x y) (asx : Alineables n s x) (hsx : ¬ s ≅ₜ x)
    (h : s ⇧ x ≅ₜ s ⇧ y) : x ⇧ y ≅ₜ s ⇧ x := by
  have hx' : x ≤ᵤ s ⇧ x := (arriba_specO s x).2.2
  have hy' : y ≤ᵤ s ⇧ x := prop14b (arriba_specO s y).2.2 h.symm
  exact cong_de_u_nivel (prop34aO hx' hy')
    (by rw [delta_sup_alin hx hy axy hxy, delta_sup_alin hs hx asx hsx])

/-- Paso común: si `I` está debajo de `x` y de `y`, y las rectas `s ⇧ x`, `s ⇧ y` son
distintas, `I` está debajo de `s`. -/
theorem bajo_aux {n : ℤ} {I x y s : 𝒞} (hx : δ x = n + 1) (hy : δ y = n + 1) (hs : δ s = n + 1)
    (hIx : I ≤ᵤ x) (hIy : I ≤ᵤ y) (hsx : ¬ s ≅ₜ x) (hsy : ¬ s ≅ₜ y) (ax : Alineables n s x)
    (ay : Alineables n s y) (hne : ¬ s ⇧ x ≅ₜ s ⇧ y) : I ≤ᵤ s :=
  bajo_de_dos_rectas (delta_sup_alin hs hx ax hsx) (delta_sup_alin hs hy ay hsy) hne hs
    (arriba_specO s x).2.1 (arriba_specO s y).2.1 (plano_le hs hy ax ay)
    (prop15c hIx (arriba_specO s x).2.2) (prop15c hIy (arriba_specO s y).2.2)

theorem cong_no_sobre {x y z : 𝒞} (h : x ≅ₜ y) (hy : y ≤ᵤ z) : x ≤ᵤ z :=
  prop15c (prop13b h) hy

/-- **Estrella real**: en un triángulo `p, q, r` con `p, q` con cota inferior común, `p ⇩ q`
está debajo de todo objeto de nivel `n + 1` alineable con los tres vértices. -/
theorem estrella_real {n : ℤ} {p q r s : 𝒞} (dp : δ p = n + 1) (dq : δ q = n + 1)
    (dr : δ r = n + 1) (ds : δ s = n + 1) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q)
    (hm : mExiste p q) (apq : Alineables n p q) (apr : Alineables n p r) (aqr : Alineables n q r)
    (asp : Alineables n s p) (asq : Alineables n s q) (asr : Alineables n s r) :
    p ⇩ q ≤ᵤ s := by
  obtain ⟨-, hIp, hIq⟩ := abajo_specO hm
  have hpS : p ≤ᵤ p ⇧ q := (arriba_specO p q).2.1
  have hqS : q ≤ᵤ p ⇧ q := (arriba_specO p q).2.2
  have hrp : ¬ r ≅ₜ p := fun h => hnc (cong_no_sobre h hpS)
  have hrq : ¬ r ≅ₜ q := fun h => hnc (cong_no_sobre h hqS)
  -- `I` está debajo de `r`
  have hIr : p ⇩ q ≤ᵤ r := by
    refine bajo_aux dp dq dr hIp hIq hrp hrq (alineables_symm apr) (alineables_symm aqr) ?_
    intro h
    have c := colineal dp dq dr hpq apq (alineables_symm apr) hrp h
    exact hnc (prop14b (arriba_specO r p).2.1 c.symm)
  by_cases h1 : s ≅ₜ p
  · exact prop14b hIp h1.symm
  by_cases h2 : s ≅ₜ q
  · exact prop14b hIq h2.symm
  by_cases h3 : s ⇧ p ≅ₜ s ⇧ q
  · have c := colineal dp dq ds hpq apq asp h1 h3
    have hsr : ¬ s ≅ₜ r := fun h => hnc (cong_no_sobre h.symm
      (prop14b (arriba_specO s p).2.1 c.symm))
    refine bajo_aux dp dr ds hIp hIr h1 hsr asp asr ?_
    intro h4
    exact hnc (prop14b (prop14b (arriba_specO s r).2.2 h4.symm) c.symm)
  · exact bajo_aux dp dq ds hIp hIq h1 h2 asp asq h3

/-- El ínfimo de dos vértices alineables tiene nivel `n`. -/
theorem delta_inf_vertices {n : ℤ} {p q : 𝒞} (dp : δ p = n + 1) (dq : δ q = n + 1)
    (hpq : ¬ p ≅ₜ q) (hm : mExiste p q) (apq : Alineables n p q) : δ (p ⇩ q) = n := by
  have h1 := delta_sup_alin dp dq apq hpq
  have h2 := (arriba_specO p q).1
  have h3 := ModularO.modular p q hm
  have h4 := (abajo_specO hm).1
  omega

/-- Dos objetos de nivel `n + 1` encima de un mismo objeto de nivel `n` son alineables. -/
theorem alin_de_comun {n : ℤ} {I s s' : 𝒞} (dI : δ I = n) (ds : δ s = n + 1) (ds' : δ s' = n + 1)
    (h : I ≤ᵤ s) (h' : I ≤ᵤ s') : Alineables n s s' := by
  refine (alineables_iff_mu ds ds').2 ?_
  obtain ⟨hm, hle⟩ := le_mValO h h'
  rw [infimoIdeal_de_m hm]
  omega

/-- **La propiedad del triángulo vale para todo triángulo real** (`p` y `q` con cota inferior
común), en todo modelo del sistema mínimo. -/
theorem trianguloCerrado_real {n : ℤ} {p q r : 𝒞} (dp : δ p = n + 1) (dq : δ q = n + 1)
    (dr : δ r = n + 1) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q) (hm : mExiste p q)
    (apq : Alineables n p q) (apr : Alineables n p r) (aqr : Alineables n q r) :
    ∀ s ∈ ptsTri n p q r, ∀ s' ∈ ptsTri n p q r, Alineables n s s' := by
  rintro s ⟨ds, asp, asq, asr⟩ s' ⟨ds', asp', asq', asr'⟩
  exact alin_de_comun (delta_inf_vertices dp dq hpq hm apq) ds ds'
    (estrella_real dp dq dr ds hpq hnc hm apq apr aqr asp asq asr)
    (estrella_real dp dq dr ds' hpq hnc hm apq apr aqr asp' asq' asr')

/-- Los objetos alineables con un triángulo real son los puntos encima de `p ⇩ q`. -/
theorem ptsTri_real {n : ℤ} {p q r : 𝒞} (dp : δ p = n + 1) (dq : δ q = n + 1)
    (dr : δ r = n + 1) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q) (hm : mExiste p q)
    (apq : Alineables n p q) (apr : Alineables n p r) (aqr : Alineables n q r) (s : 𝒞) :
    s ∈ ptsTri n p q r ↔ s ∈ (familiaDe (p ⇩ q)).pts := by
  have dI := delta_inf_vertices dp dq hpq hm apq
  obtain ⟨-, hIp, hIq⟩ := abajo_specO hm
  have hIr : p ⇩ q ≤ᵤ r := by
    have hrS : r ∈ ptsTri n p q r := ⟨dr, alineables_symm apr, alineables_symm aqr,
      ⟨r, prop15a r, prop15a r, by omega⟩⟩
    exact estrella_real dp dq dr dr hpq hnc hm apq apr aqr hrS.2.1 hrS.2.2.1 hrS.2.2.2
  constructor
  · rintro ⟨ds, asp, asq, asr⟩
    exact ⟨estrella_real dp dq dr ds hpq hnc hm apq apr aqr asp asq asr, by rw [ds, dI]⟩
  · rintro ⟨hIs, ds⟩
    rw [dI] at ds
    exact ⟨ds, alin_de_comun dI ds dp hIs hIp, alin_de_comun dI ds dq hIs hIq,
      alin_de_comun dI ds dr hIs hIr⟩

/-- **Fondo máximo de un triángulo real**: todo fondo de nivel `n` que tiene a `p, q, r` como
puntos está dentro del fondo real de `p ⇩ q`. -/
theorem maximo_real (G : Fondo 𝒞) {p q r : 𝒞} (hp : G.Punto p) (hq : G.Punto q)
    (hr : G.Punto r) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q) (hm : mExiste p q) :
    (fondoDe (p ⇩ q)).nivel = G.nivel ∧ G.sobre ⊆ (fondoDe (p ⇩ q)).sobre := by
  have apq := G.alin_de_fondo hp hq
  refine ⟨delta_inf_vertices hp.2 hq.2 hpq hm apq, ?_⟩
  intro X hX
  obtain ⟨s, hsG, hsδ, hsX⟩ := G.punto_bajo hX
  have hs : G.Punto s := ⟨hsG, hsδ⟩
  have h := (ptsTri_real hp.2 hq.2 hr.2 hpq hnc hm apq (G.alin_de_fondo hp hr)
    (G.alin_de_fondo hq hr) s).1
    ⟨hsδ, G.alin_de_fondo hs hp, G.alin_de_fondo hs hq, G.alin_de_fondo hs hr⟩
  exact ⟨s, h, hsX⟩

/-- **Todo fondo real no degenerado está en un único fondo máximo**: el fondo real del objeto
`p ⇩ q`, para cualquier triángulo `p, q, r` del fondo. Contiene al fondo dado y contiene a todo
fondo del mismo nivel que lo contenga. -/
theorem Fondo.real_maximo (F : Fondo 𝒞) (hR : F.Real) {p q r : 𝒞} (hp : F.Punto p)
    (hq : F.Punto q) (hr : F.Punto r) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q) :
    (fondoDe (p ⇩ q)).nivel = F.nivel ∧ F.sobre ⊆ (fondoDe (p ⇩ q)).sobre ∧
      ∀ G : Fondo 𝒞, G.nivel = F.nivel → F.sobre ⊆ G.sobre →
        G.sobre ⊆ (fondoDe (p ⇩ q)).sobre := by
  obtain ⟨o, ho⟩ := hR
  have hm : mExiste p q := prop22cO (ho p hp.1) (ho q hq.1)
  obtain ⟨h1, h2⟩ := maximo_real F hp hq hr hpq hnc hm
  refine ⟨h1, h2, fun G hG hFG => ?_⟩
  have lift : ∀ {t : 𝒞}, F.Punto t → G.Punto t := fun ht => ⟨hFG ht.1, by rw [ht.2, hG]⟩
  exact (maximo_real G (lift hp) (lift hq) (lift hr) hpq hnc hm).2

/-- Si dos vértices están en la recta del tercero con otro, el triángulo no es tal: auxiliar
para permutar los vértices. -/
theorem no_alineado_perm {n : ℤ} {p q r : 𝒞} (dp : δ p = n + 1) (dq : δ q = n + 1)
    (dr : δ r = n + 1) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q) (apq : Alineables n p q)
    (apr : Alineables n p r) : ¬ p ≅ₜ r ∧ ¬ q ≤ᵤ p ⇧ r := by
  have hpr : ¬ p ≅ₜ r := fun h => hnc (cong_no_sobre h.symm (arriba_specO p q).2.1)
  refine ⟨hpr, fun h => hnc ?_⟩
  have hle : p ⇧ q ≤ᵤ p ⇧ r := prop34aO (arriba_specO p r).2.1 h
  have c := cong_de_u_nivel hle (by rw [delta_sup_alin dp dq apq hpq, delta_sup_alin dp dr apr hpr])
  exact prop14b (arriba_specO p r).2.2 c.symm

/-- **Dónde puede fallar la propiedad del triángulo**: si `s, s'` son alineables con un
triángulo `p, q, r` pero no entre sí, entonces ningún par de vértices tiene cota inferior común
(el triángulo es totalmente ideal), `δ(s ⇧ s') = n + 3` y `s ⇧ s'` es el plano `(p ⇧ q) ⇧ r`, que
contiene a los cinco objetos. -/
theorem falla_en_un_plano {n : ℤ} {p q r s s' : 𝒞} (dp : δ p = n + 1) (dq : δ q = n + 1)
    (dr : δ r = n + 1) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q) (apq : Alineables n p q)
    (apr : Alineables n p r) (aqr : Alineables n q r) (hs : s ∈ ptsTri n p q r)
    (hs' : s' ∈ ptsTri n p q r) (hf : ¬ Alineables n s s') :
    ¬ mExiste p q ∧ ¬ mExiste p r ∧ ¬ mExiste q r ∧ δ (s ⇧ s') = n + 3 ∧
      (p ⇧ q) ⇧ r ≅ₜ s ⇧ s' := by
  obtain ⟨ds, asp, asq, asr⟩ := hs
  obtain ⟨ds', asp', asq', asr'⟩ := hs'
  -- los tres pares de vértices son ideales
  have i1 : ¬ mExiste p q := fun hm =>
    hf (trianguloCerrado_real dp dq dr hpq hnc hm apq apr aqr s ⟨ds, asp, asq, asr⟩ s'
      ⟨ds', asp', asq', asr'⟩)
  obtain ⟨hpr, hnc2⟩ := no_alineado_perm dp dq dr hpq hnc apq apr
  have i2 : ¬ mExiste p r := fun hm =>
    hf (trianguloCerrado_real dp dr dq hpr hnc2 hm apr apq (alineables_symm aqr) s
      ⟨ds, asp, asr, asq⟩ s' ⟨ds', asp', asr', asq'⟩)
  have hqp : ¬ q ≅ₜ p := fun h => hpq h.symm
  have hnc' : ¬ r ≤ᵤ q ⇧ p := fun h => hnc (prop14b h (prop29dO q p))
  obtain ⟨hqr, hnc3⟩ := no_alineado_perm dq dp dr hqp hnc' (alineables_symm apq) aqr
  have i3 : ¬ mExiste q r := fun hm =>
    hf (trianguloCerrado_real dq dr dp hqr hnc3 hm aqr (alineables_symm apq)
      (alineables_symm apr) s ⟨ds, asq, asr, asp⟩ s' ⟨ds', asq', asr', asp'⟩)
  -- el nivel de `s ⇧ s'`
  have cota : ∀ x : 𝒞, δ x = n + 1 → Alineables n s x → Alineables n s' x →
      s ⇧ s' ≤ᵤ (x ⇧ s) ⇧ (x ⇧ s') ∧ δ ((x ⇧ s) ⇧ (x ⇧ s')) ≤ n + 3 := by
    intro x dx ax ax'
    obtain ⟨-, h1, h2⟩ := arriba_specO (x ⇧ s) (x ⇧ s')
    refine ⟨prop34aO (prop15c (arriba_specO x s).2.2 h1) (prop15c (arriba_specO x s').2.2 h2),
      plano_le dx ds' (alineables_symm ax) (alineables_symm ax')⟩
  have hgt : n + 2 < δ (s ⇧ s') := by
    by_contra h
    exact hf ⟨s ⇧ s', (arriba_specO s s').2.1, (arriba_specO s s').2.2, by omega⟩
  have cp := cota p dp asp asp'
  have hss : δ (s ⇧ s') = n + 3 := by
    have e1 : δ (s ⇧ s') ≤ δ ((p ⇧ s) ⇧ (p ⇧ s')) := cp.1.1
    have e2 := cp.2
    omega
  have bajo : ∀ x : 𝒞, δ x = n + 1 → Alineables n s x → Alineables n s' x → x ≤ᵤ s ⇧ s' := by
    intro x dx ax ax'
    obtain ⟨d1, d2⟩ := cota x dx ax ax'
    have c := cong_de_u_nivel d1 (by have := d1.1; omega)
    exact prop14b (prop15c (arriba_specO x s).2.1 (arriba_specO (x ⇧ s) (x ⇧ s')).2.1) c.symm
  have hp' := bajo p dp asp asp'
  have hq' := bajo q dq asq asq'
  have hr' := bajo r dr asr asr'
  have hPi : (p ⇧ q) ⇧ r ≤ᵤ s ⇧ s' := prop34aO (prop34aO hp' hq') hr'
  have hPid : δ ((p ⇧ q) ⇧ r) = n + 3 := by
    have hle := hPi.1
    have hge := (arriba_specO (p ⇧ q) r).2.1.1
    rw [delta_sup_alin dp dq apq hpq] at hge
    rcases lt_or_eq_of_le hge with h | h
    · omega
    · exfalso
      have c := cong_de_u_nivel (arriba_specO (p ⇧ q) r).2.1
        (by rw [delta_sup_alin dp dq apq hpq]; exact h)
      exact hnc (prop14b (arriba_specO (p ⇧ q) r).2.2 c.symm)
  exact ⟨i1, i2, i3, hss, cong_de_u_nivel hPi (by rw [hPid, hss])⟩

/-- En un fondo no degenerado, para dos puntos distintos `p, q` hay un punto fuera de la recta
`p ⇧ q`. -/
theorem Fondo.punto_fuera (F : Fondo 𝒞) (hF : F.NoDegenerado) {p q : 𝒞} (hp : F.Punto p)
    (hq : F.Punto q) (hpq : ¬ p ≅ₜ q) : ∃ r, F.Punto r ∧ ¬ r ≤ᵤ p ⇧ q := by
  by_contra h
  push Not at h
  have hR : F.Recta (p ⇧ q) := (Fondo.GI1 hp hq hpq).1
  exact Fondo.degenerado_de_recta F hR h hF

/-- **Un fondo no degenerado es ideal si y solo si dos puntos distintos cualesquiera de él no
tienen cota inferior común.** -/
theorem Fondo.ideal_iff_sin_cota (F : Fondo 𝒞) (hF : F.NoDegenerado) :
    F.Ideal ↔ ∀ p q : 𝒞, F.Punto p → F.Punto q → ¬ p ≅ₜ q → ¬ mExiste p q := by
  constructor
  · intro hI p q hp hq hpq hm
    obtain ⟨r, hr, hnc⟩ := F.punto_fuera hF hp hq hpq
    apply hI
    refine ⟨p ⇩ q, fun X hX => ?_⟩
    obtain ⟨s, hsF, hsδ, hsX⟩ := F.punto_bajo hX
    have hs : F.Punto s := ⟨hsF, hsδ⟩
    exact prop15c (estrella_real hp.2 hq.2 hr.2 hsδ hpq hnc hm (F.alin_de_fondo hp hq)
      (F.alin_de_fondo hp hr) (F.alin_de_fondo hq hr) (F.alin_de_fondo hs hp)
      (F.alin_de_fondo hs hq) (F.alin_de_fondo hs hr)) hsX
  · rintro h ⟨o, ho⟩
    obtain ⟨p, q, -, hp, hq, -, hpq, -⟩ := hF
    exact h p q hp hq hpq (prop22cO (ho p hp.1) (ho q hq.1))

/-- **Sin paralelas, todo fondo no degenerado es real.** -/
theorem Fondo.real_de_sin_paralelas (hm : ∀ A B : 𝒞, mExiste A B) (F : Fondo 𝒞)
    (hF : F.NoDegenerado) : F.Real := by
  by_contra hI
  have hF' := hF
  obtain ⟨p, q, -, hp, hq, -, hpq, -⟩ := hF'
  exact (F.ideal_iff_sin_cota hF).1 hI p q hp hq hpq (hm p q)

/-- Auxiliar: en un triángulo con `x` sin cota inferior común con `y` ni con `z`, un objeto `s`
alineable con los tres y distinto de `x` no tiene cota inferior común con `x`. -/
theorem sin_cota_con_vertice {n : ℤ} {x y z s : 𝒞} (dx : δ x = n + 1) (dy : δ y = n + 1)
    (dz : δ z = n + 1) (ds : δ s = n + 1) (hxy : ¬ x ≅ₜ y) (hnc : ¬ z ≤ᵤ x ⇧ y)
    (axy : Alineables n x y) (axz : Alineables n x z) (ixy : ¬ mExiste x y)
    (ixz : ¬ mExiste x z) (asx : Alineables n s x) (asy : Alineables n s y)
    (asz : Alineables n s z) (hsx : ¬ s ≅ₜ x) : ¬ mExiste s x := by
  intro hm
  obtain ⟨-, hJs, hJx⟩ := abajo_specO hm
  obtain ⟨hxz, hnc2⟩ := no_alineado_perm dx dy dz hxy hnc axy axz
  -- `s` está en la recta de `x` con `w`, para `w = y` y `w = z`
  have enRecta : ∀ w : 𝒞, δ w = n + 1 → ¬ x ≅ₜ w → Alineables n x w → Alineables n s w →
      ¬ mExiste x w → s ≤ᵤ x ⇧ w := by
    intro w dw hxw axw asw ixw
    have hws : ¬ w ≅ₜ s := fun h => ixw ⟨_, mem_orbInf2.2 ⟨hJx, prop14b hJs h.symm⟩⟩
    have hwx : ¬ w ≅ₜ x := fun h => hxw h.symm
    by_cases hl : w ⇧ s ≅ₜ w ⇧ x
    · have c := colineal ds dx dw hsx asx (alineables_symm asw) hws hl
      exact prop14b (prop14b (arriba_specO s x).2.1 c) (hl.trans (prop29dO w x))
    · exact absurd ⟨_, mem_orbInf2.2 ⟨hJx, bajo_aux ds dx dw hJs hJx hws hwx
        (alineables_symm asw) (alineables_symm axw) hl⟩⟩ ixw
  have h1 := enRecta y dy hxy axy asy ixy
  have h2 := enRecta z dz hxz axz asz ixz
  have hne : ¬ x ⇧ y ≅ₜ x ⇧ z := fun h => hnc (prop14b (arriba_specO x z).2.2 h.symm)
  have hsx' : s ≤ᵤ x := bajo_de_dos_rectas (delta_sup_alin dx dy axy hxy)
    (delta_sup_alin dx dz axz hxz) hne dx (arriba_specO x y).2.1 (arriba_specO x z).2.1
    (plano_le dx dz axy axz) h1 h2
  exact hsx (cong_de_u_nivel hsx' (by rw [ds, dx]))

/-- **En un triángulo totalmente ideal**, todo objeto alineable con los tres vértices que no es
un vértice no tiene cota inferior común con ninguno de ellos. -/
theorem ideal_sin_cota {n : ℤ} {p q r s : 𝒞} (dp : δ p = n + 1) (dq : δ q = n + 1)
    (dr : δ r = n + 1) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q) (apq : Alineables n p q)
    (apr : Alineables n p r) (aqr : Alineables n q r) (i1 : ¬ mExiste p q)
    (i2 : ¬ mExiste p r) (i3 : ¬ mExiste q r) (hs : s ∈ ptsTri n p q r) (h1 : ¬ s ≅ₜ p)
    (h2 : ¬ s ≅ₜ q) (h3 : ¬ s ≅ₜ r) : ¬ mExiste s p ∧ ¬ mExiste s q ∧ ¬ mExiste s r := by
  obtain ⟨ds, asp, asq, asr⟩ := hs
  have sym : ∀ {a b : 𝒞}, ¬ mExiste a b → ¬ mExiste b a := fun h h' => h ((obs4_10O _ _).1.1 h')
  obtain ⟨hpr, hnc2⟩ := no_alineado_perm dp dq dr hpq hnc apq apr
  have hqp : ¬ q ≅ₜ p := fun h => hpq h.symm
  have hnc' : ¬ r ≤ᵤ q ⇧ p := fun h => hnc (prop14b h (prop29dO q p))
  obtain ⟨hqr, hnc3⟩ := no_alineado_perm dq dp dr hqp hnc' (alineables_symm apq) aqr
  have hrp : ¬ r ≅ₜ p := fun h => hpr h.symm
  have hnc4 : ¬ q ≤ᵤ r ⇧ p := fun h => hnc2 (prop14b h (prop29dO r p))
  refine ⟨sin_cota_con_vertice dp dq dr ds hpq hnc apq apr i1 i2 asp asq asr h1,
    sin_cota_con_vertice dq dr dp ds hqr hnc3 aqr (alineables_symm apq) i3 (sym i1) asq asr asp h2,
    sin_cota_con_vertice dr dp dq ds hrp hnc4 (alineables_symm apr) (alineables_symm aqr) (sym i2)
      (sym i3) asr asp asq h3⟩

/-- Un objeto congruente con un vértice es alineable con todo objeto alineable con ese vértice:
en una falla de la propiedad del triángulo, `s` y `s'` no son vértices. -/
theorem vertice_alineable {n : ℤ} {s x s' : 𝒞} (h : s ≅ₜ x) (a : Alineables n s' x) :
    Alineables n s s' := by
  obtain ⟨L, h1, h2, h3⟩ := a
  exact ⟨L, prop15c (prop13b h) h2, h1, h3⟩

end EstructuraConglomerado

end Dimz

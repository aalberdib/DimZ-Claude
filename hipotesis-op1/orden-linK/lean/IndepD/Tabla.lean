import IndepD.Puente

/-!
# Resumen: independencia de D0, D1 y D2 en el sistema mínimo de la opción 1

| Enunciado | Resultado | Teorema |
|---|---|---|
| D0 | independiente | `sepD0_canedo`, `sepD0_libreP`, `sepD0_linR` (y `sepD0_de` en todo modelo) |
| D0 | es solo una normalización de `t` | `Pre.normalizar`, `Pre.sistema_conT` |
| D1 | se deduce de D2 + Ax1 + Ax2.b + Ax5.i | `Pre.d1_de_d2`, `Pre.dep_d1` |
| D2 | se deduce de D1 + Ax3.a + Ax3.b | `Pre.d2_de_d1`, `Pre.dep_d2` |
| D1 ∧ D2 | equivale a D★ (dos niveles distintos) | `Pre.d12_iff`, `Pre.sistemas_equiv`, `reemplazo` |
| D★ | independiente (un solo nivel `d`, cualquier `d ∈ ℤ`) | `Pre.un_nivel`, `Pre.sep_d12` |
| Definiciones | iguales a las del consolidado | `pre_minimo_iff` |
-/

namespace Dimz.IndepD

/-- D★ (= D1 ∧ D2) falla en el nivel `-3` y todo lo demás vale. -/
example : (Pre.nivelUnico (-3)).D0 ∧ (Pre.nivelUnico (-3)).SistemaMinimo ∧
    ¬ (Pre.nivelUnico (-3)).D1 ∧ ¬ (Pre.nivelUnico (-3)).D2 :=
  ⟨(Pre.sep_d12 (-3)).1, (Pre.sep_d12 (-3)).2.1, (Pre.sep_d12 (-3)).2.2.1,
    (Pre.sep_d12 (-3)).2.2.2.1⟩

end Dimz.IndepD

#print axioms Dimz.IndepD.Pre.d2_de_d1
#print axioms Dimz.IndepD.Pre.d1_de_d2
#print axioms Dimz.IndepD.Pre.dep_d1
#print axioms Dimz.IndepD.Pre.dep_d2
#print axioms Dimz.IndepD.Pre.niveles
#print axioms Dimz.IndepD.Pre.d12_iff
#print axioms Dimz.IndepD.Pre.sistemas_equiv
#print axioms Dimz.IndepD.Pre.un_nivel
#print axioms Dimz.IndepD.Pre.sep_d12
#print axioms Dimz.IndepD.Pre.sepD0
#print axioms Dimz.IndepD.Pre.normalizar
#print axioms Dimz.IndepD.pre_minimo_iff
#print axioms Dimz.IndepD.reemplazo
#print axioms Dimz.IndepD.sepD0_de
#print axioms Dimz.IndepD.sepD0_canedo
#print axioms Dimz.IndepD.sepD0_libreP
#print axioms Dimz.IndepD.sepD0_linR

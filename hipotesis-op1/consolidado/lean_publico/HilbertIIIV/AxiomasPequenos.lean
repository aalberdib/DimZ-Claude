import HilbertIIIV.PequenosLin
open HilbertIIIV Carta

/-! Casos concretos: planos de orden 2, 3, 4 y 5 en cualquier nivel `n`, y uno en nivel −7. -/
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
example (n : ℤ) := planos_en_todo_nivel (ZMod 2) n
example (n : ℤ) := planos_en_todo_nivel (ZMod 3) n
example (n : ℤ) := planos_en_todo_nivel (GaloisField 2 2) n
example (n : ℤ) := planos_en_todo_nivel (ZMod 5) n
example := planos_en_todo_nivel (ZMod 2) (-7)
example : Nat.card (ZMod 2) = 2 := by simp
example : Nat.card (ZMod 3) = 3 := by simp
example : Nat.card (GaloisField 2 2) = 4 := by rw [GaloisField.card _ _ (by norm_num)]; norm_num
example : Nat.card (ZMod 5) = 5 := by simp

#check @anillo_en_ventana_tres
#check @planos_en_todo_nivel
#print axioms Carta.tr_dos_pares
#print axioms Carta.tercera_paralela
#print axioms Carta.T_rep
#print axioms Carta.T_cambio
#print axioms Carta.T_conm
#print axioms Carta.T_comp
#print axioms Carta.Hm_cambio
#print axioms Carta.Hm_suma
#print axioms Carta.uniq
#print axioms Carta.anillo
#print axioms Carta.plano_K2
#print axioms anillo_en_ventana_tres
#print axioms plano_K2_en_ventana_tres
#print axioms desPl_orden2
#print axioms anillo_orden2
#print axioms Carta.conm_de_finita
#print axioms Carta.orden_potencia_primo
#print axioms lin_generada
#print axioms lin_tresPuntos
#print axioms lin_anillo
#print axioms lin_card
#print axioms planos_en_todo_nivel

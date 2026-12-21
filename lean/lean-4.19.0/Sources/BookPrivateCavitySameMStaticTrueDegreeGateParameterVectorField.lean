module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterVector
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section

variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

abbrev DegreeGateJetState (E T : Type) := (E×T)→Fin 4→ℝ

def Catalog.degreeGateParameterField (C : Catalog (E:=E) (T:=T)) (τ : T)
    (x : ℝ×DegreeGateJetState E T) : DegreeGateJetState E T :=
  fun j=>(C.degreeGateParameterWeighted τ (fun e q=>DegreeGateParameterJet.freeze (x.2 (e,q))) j.1 j.2).vec x.1

omit [Fintype E] [Fintype T] in
theorem degree_gate_parameter_weighted_freeze (C : Catalog (E:=E) (T:=T))
    (τ : T) (J : E→T→DegreeGateParameterJet) (e : E) (q : T) (a : ℝ) :
    (C.degreeGateParameterWeighted τ (fun e q=>DegreeGateParameterJet.freeze ((J e q).vec a)) e q).vec a =
      (C.degreeGateParameterWeighted τ J e q).vec a := by
  have hf (J₀ : DegreeGateParameterJet) :
      let K := DegreeGateParameterJet.freeze (J₀.vec a)
      K.v a=J₀.v a ∧ K.d a=J₀.d a ∧ K.dd a=J₀.dd a ∧ K.ddd a=J₀.ddd a := ⟨rfl,rfl,rfl,rfl⟩
  have hProd (L : List T) (g : E) :
      let U := DegreeGateParameterJet.prod (fun o=>(DegreeGateParameterJet.freeze ((J g o).vec a)).oneSub) L
      let V := DegreeGateParameterJet.prod (fun o=>(J g o).oneSub) L
      U.v a=V.v a ∧ U.d a=V.d a ∧ U.dd a=V.dd a ∧ U.ddd a=V.ddd a := by
    induction L with
    | nil => exact ⟨rfl,rfl,rfl,rfl⟩
    | cons o L ih =>
      obtain ⟨h₀,h₁,h₂,h₃⟩ := ih
      obtain ⟨j₀,j₁,j₂,j₃⟩ := hf (J g o)
      simp only [DegreeGateParameterJet.prod,DegreeGateParameterJet.mul,DegreeGateParameterJet.oneSub] at *
      exact ⟨by rw [j₀,h₀],by rw [j₀,j₁,h₀,h₁],by rw [j₀,j₁,j₂,h₀,h₁,h₂],
        by rw [j₀,j₁,j₂,j₃,h₀,h₁,h₂,h₃]⟩
  have hL := hProd ((C.offers (C.left e q)).erase q).toList (C.left e q)
  have hR := hProd ((C.offers (C.right e q)).erase q).toList (C.right e q)
  let W := C.degreeGateParameterWeighted τ (fun e q=>DegreeGateParameterJet.freeze ((J e q).vec a)) e q
  let Z := C.degreeGateParameterWeighted τ J e q
  have H : W.v a=Z.v a ∧ W.d a=Z.d a ∧ W.dd a=Z.dd a ∧ W.ddd a=Z.ddd a := by
    dsimp only [W,Z,Catalog.degreeGateParameterWeighted,Catalog.degreeGateParameterOmit,DegreeGateParameterJet.mul]
    rw [hL.1,hL.2.1,hL.2.2.1,hL.2.2.2,hR.1,hR.2.1,hR.2.2.1,hR.2.2.2]
    exact ⟨rfl,rfl,rfl,rfl⟩
  change W.vec a=Z.vec a
  funext i
  fin_cases i
  · exact H.1
  · exact H.2.1
  · exact H.2.2.1
  · exact H.2.2.2

theorem degree_gate_parameter_field_contDiff (C : Catalog (E:=E) (T:=T)) (τ : T) :
    ContDiff ℝ 1 (C.degreeGateParameterField τ) := by
  apply contDiff_pi.mpr
  intro j
  apply contDiff_pi.mpr
  intro i
  let J : (ℝ×DegreeGateJetState E T)→E→T→DegreeGateParameterJet :=
    fun x e q=>DegreeGateParameterJet.freeze (x.2 (e,q))
  have hJ (g : E) (o : T) : DegreeGateParameterJet.EvalSmooth (fun x=>J x g o) Prod.fst := by
    unfold DegreeGateParameterJet.EvalSmooth J DegreeGateParameterJet.freeze
    refine ⟨?_,?_,?_,?_⟩ <;> fun_prop
  have hW : DegreeGateParameterJet.EvalSmooth (fun x=>C.degreeGateParameterWeighted τ (J x) j.1 j.2) Prod.fst := by
    apply DegreeGateParameterJet.mul_smooth
    · apply DegreeGateParameterJet.mul_smooth <;>
        exact DegreeGateParameterJet.affine_smooth _ _ _ contDiff_fst
    · apply DegreeGateParameterJet.mul_smooth <;> apply DegreeGateParameterJet.prod_smooth <;>
        exact fun o _=>DegreeGateParameterJet.oneSub_smooth _ _ (hJ _ o)
  fin_cases i
  · exact hW.1
  · exact hW.2.1
  · exact hW.2.2.1
  · exact hW.2.2.2

end
end JSP960.BookPrivateCavity

module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedParentPair
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedIncidence
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_parent_row_local (e : Edge) (t τ : Offer) (he : e∈t.edges) :
    (∑ b∈t.edges.toFinset, if degreeGateAttenuated b t τ then (1:ℝ) else 0) =
       2*((if e∈τ.edges then (1:ℝ) else 0)+(if degreeGateAttenuated e t τ then 1 else 0)-
         (if t=τ then 1 else 0)) := by
  by_cases h : t=τ
  · subst τ
    simp [degreeGateAttenuated,he]
  by_cases heτ : e∈τ.edges
  · have hOff : ¬degreeGateAttenuated e t τ := by
      rintro ⟨_,g,hg,hge,hgτ⟩
      exact hge (degree_gate_affected_unique_child t τ h g e hg he hgτ heτ)
    rw [degree_gate_parent_affected_total t τ h e he heτ]
    simp [h,heτ,hOff]
  · by_cases hAct : degreeGateAttenuated e t τ
    · have hAct' := hAct
      obtain ⟨_,g,hg,_,hgτ⟩ := hAct'
      rw [degree_gate_parent_affected_total t τ h g hg hgτ]
      simp [h,heτ,hAct]
    · have hb (b : Edge) : ¬degreeGateAttenuated b t τ := by
        rintro ⟨_,g,hg,_,hgτ⟩
        exact hAct ⟨h,g,hg,fun hz=>heτ (hz ▸ hgτ),hgτ⟩
      simp [h,heτ,hAct,hb]

theorem degree_gate_parent_row_sum (A : Finset Offer) (τ : Offer) (hτ : τ∈A) (e : Edge) :
    let B := A.filter fun t=>e∈t.edges
    let k := fun t=>if degreeGateAttenuated e t τ then (1:ℝ) else 0
    (∑ t∈B,∑ b∈t.edges.toFinset,if degreeGateAttenuated b t τ then (1:ℝ) else 0) =
       2*(((B.card:ℝ)-1)*degreeGateIncWeight τ e+(∑ t∈B,k t)) := by
  intro B k
  have H : (∑ t∈B,if t=τ then (1:ℝ) else 0)=degreeGateIncWeight τ e := by
    rw [Finset.sum_ite_eq']
    simp [B,hτ,degreeGateIncWeight]
  have hLocal (t : Offer) (ht : t∈B) :
      (∑ b∈t.edges.toFinset,if degreeGateAttenuated b t τ then (1:ℝ) else 0)=
        2*(degreeGateIncWeight τ e+k t-(if t=τ then 1 else 0)) :=
    degree_gate_parent_row_local e t τ (mem_filter.mp ht).2
  calc
    _ = ∑ t∈B,2*(degreeGateIncWeight τ e+k t-(if t=τ then 1 else 0)) := sum_congr rfl hLocal
    _ = _ := by rw [←mul_sum,sum_sub_distrib,sum_add_distrib,H,sum_const,nsmul_eq_mul]; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

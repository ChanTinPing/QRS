module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedIncidence
public import TerminalEdgeMassNativePrefixPhysicalSecond
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def degreeGateFaceWeightedAction (T : Finset Offer) (h : ℝ)
    (w : Offer→ℝ) (b F : Edge→ℝ) (e : Edge) : ℝ :=
  (b e/h)*∑ q∈T.filter (fun q=>e∈q.edges),w q*∑ f∈q.edges.toFinset.erase e,F f

theorem degree_gate_weighted_source_exact (T : Finset Offer) (τ : Offer) (h : ℝ)
    (W : Offer→ℝ) (B : Edge→ℝ) (e : Edge) (hτ : τ∈T) :
    (B e/h)*(∑ q∈T.filter (fun q=>e∈q.edges),W q*
      (if degreeGateAttenuated e q τ then (1:ℝ) else 0)) =
      degreeGateFaceWeightedAction T h W B (degreeGateIncWeight τ) e-
        (2*(B e/h)*W τ)*degreeGateIncWeight τ e := by
  classical
  let C := T.filter fun q=>e∈q.edges
  let I := degreeGateIncWeight τ
  have hP (q : Offer) (hq : q∈C) :
      (∑ f∈q.edges.toFinset.erase e,I f)=
        (if degreeGateAttenuated e q τ then (1:ℝ) else 0)+(if q=τ then 2 else 0) := by
    have he := (mem_filter.mp hq).2
    have hS (P Q : Finset Edge) :
        (∑ f∈P,if f∈Q then (1:ℝ) else 0)=((P∩Q).card:ℝ) := by
      rw [←sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      congr 1
    calc
      _ = (((q.edges.toFinset.erase e)∩τ.edges.toFinset).card:ℝ) := by
         simpa [I,degreeGateIncWeight] using hS (q.edges.toFinset.erase e) τ.edges.toFinset
      _ = ∑ f∈τ.edges.toFinset,(if f≠e ∧ f∈q.edges then (1:ℝ) else 0) := by
        rw [←sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
        have hEq : (q.edges.toFinset.erase e)∩τ.edges.toFinset =
            τ.edges.toFinset.filter (fun f=>f≠e ∧ f∈q.edges) := by
          ext f
          simp only [mem_inter,mem_erase,List.mem_toFinset,mem_filter]
          tauto
        rw [hEq]
      _ = _ := degree_gate_row_source_local e q τ he
  have hDiag :
      (∑ q∈C,W q*(if q=τ then (2:ℝ) else 0))=2*W τ*I e := by
    simp_rw [mul_ite,mul_zero]
    rw [sum_ite_eq']
    by_cases h : e∈τ.edges
    · simp [C,I,degreeGateIncWeight,h,hτ,mul_comm]
    · simp [C,I,degreeGateIncWeight,h]
  change (B e/h)*_=(B e/h)*(∑ q∈C,W q*∑ f∈q.edges.toFinset.erase e,I f)-_
  rw [sum_congr rfl (fun q hq=>congrArg (fun z=>W q*z) (hP q hq))]
  simp_rw [mul_add,sum_add_distrib]
  rw [hDiag]
  ring

#print axioms degree_gate_weighted_source_exact
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

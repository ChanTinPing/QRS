module

public import TerminalEdgeMassNativePrefixFrobeniusIntegral
public import BookPrivateCavityLinkTrace
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory intervalIntegral JSP960.BookPrivateCavity
open scoped BigOperators
noncomputable section

theorem degree_gate_euclidean_integral_square {α : Type*} [Fintype α]
    (s : ℝ) (hs : 0≤s) (F : ℝ→EuclideanSpace ℝ α) (hF : Continuous F) :
    ‖∫ t in (0:ℝ)..s,F t‖^2≤s*(∫ t in (0:ℝ)..s,‖F t‖^2) := by
  have hCoord (j : α) :
      (∫ t in (0:ℝ)..s,F t) j=∫ t in (0:ℝ)..s,(F t) j := by
    let L := PiLp.proj (𝕜:=ℝ) 2 (fun _ : α=>ℝ) j
    change L (∫ t in (0:ℝ)..s,F t)=∫ t in (0:ℝ)..s,L (F t)
    exact (L.intervalIntegral_comp_comm (hF.intervalIntegrable 0 s)).symm
  rw [euclidean_norm_sq]
  simp only [hCoord]
  have hc (j : α) : Continuous (fun t=>(F t) j) :=
    (PiLp.proj (𝕜:=ℝ) 2 (fun _ : α=>ℝ) j).continuous.comp hF
  have H := degree_gate_frobenius_integral (univ : Finset α) s hs
    (fun j t=>(F t) j) (fun j _=>hc j)
  simpa only [←euclidean_norm_sq] using H

theorem degree_gate_hilbert_integral_family {α τ : Type*} [Fintype α]
    (T : Finset τ) (s B : ℝ) (hs : 0≤s)
    (F : τ→ℝ→EuclideanSpace ℝ α) (hF : ∀ j∈T,Continuous (F j))
    (hBound : ∀ t∈Set.Icc 0 s,(∑ j∈T,‖F j t‖^2)≤B) :
    (∑ j∈T,‖∫ t in (0:ℝ)..s,F j t‖^2)≤s^2*B := by
  refine (sum_le_sum (fun j hj=>degree_gate_euclidean_integral_square s hs (F j) (hF j hj))).trans ?_
  rw [←mul_sum,←intervalIntegral.integral_finset_sum
    (fun i hi=>((hF i hi).norm.pow 2).intervalIntegrable 0 s)]
  have hCont : Continuous (fun t=>∑ i∈T,‖F i t‖^2) :=
    continuous_finset_sum _ (fun i hi=>(hF i hi).norm.pow 2)
  have hInt := integral_mono_on (μ:=volume) hs (hCont.intervalIntegrable 0 s)
    (show IntervalIntegrable (fun _ : ℝ=>B) volume 0 s from continuous_const.intervalIntegrable _ _) hBound
  exact (mul_le_mul_of_nonneg_left hInt hs).trans_eq (by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]; ring)

#print axioms degree_gate_hilbert_integral_family
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

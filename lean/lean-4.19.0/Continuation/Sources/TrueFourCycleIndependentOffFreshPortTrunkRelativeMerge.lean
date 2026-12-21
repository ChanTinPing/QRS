module

public import TrueFourCycleIndependentOffFreshActualFixedPortRelative
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Merge the ordered native entrance ports and then the live
trunk roster. Here each per-port count already includes its own
dependent gate-tip list. The whole family pays the product of
two relative errors, not a new absolute bound. -/
theorem off_fresh_merge_port_and_trunk_counts {T P Z : Type*}
    (trunks : Finset T) (ports : T→Finset P) (cells : T→P→Finset Z)
    (native : Finset Z) (nPorts : ℕ)
    (A B α β : ℝ) (_hA : 0≤A) (hB : 0≤B) (_hα : 0≤α) (hβ : 0≤β)
    (hTrunk : |(trunks.card:ℝ)-A|≤α*A)
    (hPorts : ∀ t∈trunks,(ports t).card=nPorts)
    (hCells : ∀ t∈trunks,∀ p∈ports t,|((cells t p).card:ℝ)-B|≤β*B)
    (hExact : (native.card:ℝ)=∑ t∈trunks,∑ p∈ports t,((cells t p).card:ℝ)) :
    |(native.card:ℝ)-(nPorts:ℝ)*A*B|≤(α+β+α*β)*((nPorts:ℝ)*A*B) := by
  have hRow (t : T) (ht : t∈trunks) :
      |(∑ p∈ports t,((cells t p).card:ℝ))-(nPorts:ℝ)*B|≤(nPorts:ℝ)*β*B := by
    have hConst : (∑ _∈ports t,B)=(nPorts:ℝ)*B := by simp [hPorts t ht,nsmul_eq_mul]
    rw [←hConst,←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (hCells t ht)).trans_eq ?_)
    simp only [Finset.sum_const,nsmul_eq_mul,hPorts t ht,mul_assoc]
  have hNumber : (trunks.card:ℝ)≤(1+α)*A := by nlinarith only [(abs_le.mp hTrunk).2]
  let E := ∑ t∈trunks,((∑ p∈ports t,((cells t p).card:ℝ))-(nPorts:ℝ)*B)
  have hErr : |E|≤(trunks.card:ℝ)*(nPorts:ℝ)*β*B := by
    dsimp [E]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hRow).trans_eq ?_)
    simp [nsmul_eq_mul,mul_assoc]
  have hExp :
      (native.card:ℝ)-(nPorts:ℝ)*A*B = E+
        ((trunks.card:ℝ)-A)*((nPorts:ℝ)*B) := by
    rw [hExact]
    unfold E
    rw [Finset.sum_sub_distrib]
    simp [nsmul_eq_mul]
    ring
  rw [hExp]
  have hAbsT : |((trunks.card:ℝ)-A)*((nPorts:ℝ)*B)|≤(α*A)*((nPorts:ℝ)*B) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(nPorts:ℝ)*B)]
    exact mul_le_mul_of_nonneg_right hTrunk (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add hErr hAbsT).trans ?_)
  have hPay : (trunks.card:ℝ)*((nPorts:ℝ)*β*B)≤((1+α)*A)*((nPorts:ℝ)*β*B) :=
    mul_le_mul_of_nonneg_right hNumber (by positivity)
  rw [show (trunks.card:ℝ)*(nPorts:ℝ)*β*B=(trunks.card:ℝ)*((nPorts:ℝ)*β*B) by ring]
  refine (add_le_add_right hPay _).trans_eq ?_
  ring

#print axioms off_fresh_merge_port_and_trunk_counts
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

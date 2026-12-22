module

public import BookPrivateCavitySameMReservoirCountDeleteMany
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E K : Type*} [DecidableEq E]

noncomputable def logActivityPartition (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a0 : ℂ) (w : ℂ) : ℂ :=
  partition L A C (fun _ => a0*Complex.exp w)

theorem logActivityDerivative_sum (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a0 w : ℂ) :
    HasDerivAt (logActivityPartition L A C a0)
      (∑ I∈L.powerset, if Compatible A C I then (I.card:ℂ)*(a0*Complex.exp w)^I.card else 0) w := by
  unfold logActivityPartition partition
  simp only [Finset.prod_const]
  apply HasDerivAt.fun_sum
  intro I _
  by_cases h : Compatible A C I
  · simp only [ite_eq_left h]
    have hf := ((Complex.hasDerivAt_exp w).const_mul a0).pow I.card
    have hpow : (I.card:ℂ)*(a0*Complex.exp w)^(I.card-1)*(a0*Complex.exp w) =
        (I.card:ℂ)*(a0*Complex.exp w)^I.card := by
      by_cases h0 : I.card=0
      · simp [h0]
      · have hc : I.card-1+1=I.card := by omega
        rw [mul_assoc,←pow_succ, hc]
    rwa [←hpow]
  · simp only [ite_eq_right h]
    exact hasDerivAt_const w 0

theorem logActivityDerivative_pin_sum (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a0 w : ℂ) :
    deriv (logActivityPartition L A C a0) w =
      ∑ v∈L,pinnedPartition L A C {v} (fun _ => a0*Complex.exp w) := by
  rw [(logActivityDerivative_sum L A C a0 w).deriv]
  unfold pinnedPartition
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [Finset.prod_const,Finset.singleton_subset_iff]
  by_cases hC : Compatible A C I
  · simp only [hC,true_and,ite_true]
    rw [←Finset.sum_filter]
    have hsub := Finset.mem_powerset.mp hI
    have he : L.filter (fun v => v∈I)=I := by
      ext v
      exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨hsub h,h⟩⟩
    rw [he]
    simp [nsmul_eq_mul]
  · simp [hC]

theorem logActivityDerivative_pin (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a0 w : ℂ) :
    deriv (logActivityPartition L A C a0) w =
      ∑ v∈L,(a0*Complex.exp w)*partition (L.erase v) A (oneConstraints C v) (fun _ => a0*Complex.exp w) := by
  rw [logActivityDerivative_pin_sum]
  exact Finset.sum_congr rfl (fun v hv => pinnedPartition_single L A C (fun _ => a0*Complex.exp w) v hv)

theorem logActivityDerivative_error {K : Type*} [DecidableEq K]
    (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E) (a0 w : ℂ)
    (a : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C) (hsmall : a*(1+(Δ:ℝ))≤1/16)
    (hF : ∀ v∈L,Compatible A C {v}) (hw : ‖a0*Complex.exp w‖≤a) :
    ‖deriv (logActivityPartition L A C a0) w/logActivityPartition L A C a0 w-
      (L.card:ℂ)*(a0*Complex.exp w)/(1+a0*Complex.exp w)‖≤8*(L.card:ℝ)*a^2*(Δ:ℝ) := by
  let z := a0*Complex.exp w
  let Z := logActivityPartition L A C a0 w
  let g (v : E) := partition (L.erase v) A (oneConstraints C v) (fun _ => z)
  rw [logActivityDerivative_pin]
  change ‖(∑ v∈L,z*g v)/Z-(L.card:ℂ)*z/(1+z)‖≤_
  have hc : (L.card:ℂ)*z/(1+z)=∑ _∈L,z/(1+z) := by simp [nsmul_eq_mul,mul_div_assoc]
  rw [hc,Finset.sum_div,←Finset.sum_sub_distrib]
  have he (v : E) : z*g v/Z-z/(1+z)=z*(g v/Z-1/(1+z)) := by ring
  simp_rw [he]
  apply (norm_sum_le _ _).trans
  have hstep (v : E) (hv : v∈L) : ‖z*(g v/Z-1/(1+z))‖≤8*a^2*(Δ:ℝ) := by
    have h := reservoir_log_derivative_coordinate Δ L A C (fun _ => z) a ha hA hsmall
      (fun _ => hw) v hv (hF v hv)
    rw [(partition_single_variable_derivative L A C (fun _ => z) v hv z).deriv] at h
    change ‖g v/Z-1/(1+z)‖≤8*a*(Δ:ℝ) at h
    rw [norm_mul]
    have hh := mul_le_mul hw h (norm_nonneg _) ha
    nlinarith only [hh]
  calc
    _ ≤ ∑ _∈L,8*a^2*(Δ:ℝ) := Finset.sum_le_sum hstep
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

end JSP960.BookPrivateCavity.SameM.Reservoir

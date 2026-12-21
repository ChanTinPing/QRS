module

public import CriticalQueryActualWidthBootstrap
public import CriticalQueryEmpiricalTailTransfer
@[expose] public section

/-! A fixed-sample scalar cutoff and the degree-energy estimate used for
the width bootstrap. No uniform-integrability assumption is needed here:
a finite host degree second moment suffices for this bound. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable TrueChronology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem canonical_batchscore_from_population (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : CanonicalCursor V) (D r : ℕ) (H : ℝ)
    (hH : (D:ℝ)<H) (hSize : H≤(U.state.unseen.card:ℝ))
    (hQuota : U.quota≤r) (hD : ∀ x,(hostHits G x (univ : Finset V)).card≤D) :
    BatchScoreCap G ((r:ℝ)*D/(H-D)) (canonicalArrival U) := by
  cases hz : U.state.queue.current with
  | nil =>
    unfold canonicalArrival
    simp only [hz]
    split <;> trivial
  | cons x rest =>
    let s := (hostHits G x U.state.unseen).card
    have hs : s≤D := (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hD x)
    have hsc : (s:ℝ)≤D := Nat.cast_le.mpr hs
    have hB : (s:ℝ)<U.state.unseen.card := hsc.trans_lt (hH.trans_le hSize)
    have hNat : s<U.state.unseen.card := Nat.cast_lt.mp hB
    simp only [canonicalArrival,hz,BatchScoreCap]
    refine ⟨hNat,?_⟩
    change (U.quota:ℝ)*s/((U.state.unseen.card-s:ℕ):ℝ)≤_
    rw [Nat.cast_sub hNat.le]
    have hDen : H-D≤(U.state.unseen.card:ℝ)-s := sub_le_sub hSize hsc
    have hNum : (U.quota:ℝ)*s≤(r:ℝ)*D :=
      mul_le_mul (Nat.cast_le.mpr hQuota) hsc (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact (div_le_div_of_nonneg_right hNum ((sub_pos.mpr hH).trans_le hDen).le).trans
      (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hH) hDen)

omit [Fintype V] in
theorem fixed_slice_weighted_energy_tail (P : Finset V) (r : ℕ) (hR : r≤P.card)
    (f : V→ℝ) (hf : ∀ x,0≤f x) (A : ℝ) (hA : 0<A) :
    sliceMean P r (fun S=>if A<(∑ x∈S,f x) then 1 else 0)≤
      (((r:ℝ)/P.card)*(∑ x∈P,f x))/A := by
  have h := sliceMean_mono P r (fun S=>if A<(∑ x∈S,f x) then 1 else 0)
    (fun S=>(1/A)*(∑ x∈S,f x)) (by
      intro S
      change (if A<(∑ x∈S,f x) then (1:ℝ) else 0)≤(1/A)*(∑ x∈S,f x)
      rw [one_div_mul_eq_div]
      split
      · exact (le_div_iff₀ hA).mpr (by simp only [one_mul]; exact (show A<∑ x∈S,f x from ‹_›).le)
      · exact div_nonneg (sum_nonneg fun x _=>hf x) hA.le)
  have hM : sliceMean P r (fun S=>∑ x∈S,f x)=((r:ℝ)/P.card)*(∑ x∈P,f x) := by
    rw [←weighted_sample_expectation P r hR f]
    unfold sliceMean
    exact congrArg (fun x : ℝ=>x/((P.powersetCard r).card:ℝ))
      (sum_congr rfl (fun S hS=>weighted_sample_support P S (mem_powersetCard.mp hS).1 f))
  rw [sliceMean_smul,hM,one_div_mul_eq_div] at h
  exact h

theorem actual_degree_abs_from_sample_energy (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {K : ℕ} (C : TrueChronology G univ S K) (D A : ℝ)
    (hS : ∑ x∈S,(degreeReal G x-D)^2≤A) :
    (∑ x∈(C.state K).processed,|degreeReal G x-D|)≤√((K:ℝ)*A) := by
  let U := (C.state K).processed
  let f := fun x=> |degreeReal G x-D|
  have hU : U⊆S := fun x hx=>C.retained_subset (subset_univ _) K (Nat.le_refl K) (mem_union_left _ hx)
  have hC : U.card≤K := C.processed_card K (Nat.le_refl K)
  have hc := sum_mul_sq_le_sq_mul_sq U (fun _=>(1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  have hD : (∑ x∈U,(f x)^2)≤A := by
    simp only [f,sq_abs]
    exact (sum_le_sum_of_subset_of_nonneg hU (fun x _ _=>sq_nonneg _)).trans hS
  have h := hc.trans (mul_le_mul (Nat.cast_le.mpr hC) hD (sum_nonneg (fun _ _=>sq_nonneg _)) (Nat.cast_nonneg _))
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

#print axioms canonical_batchscore_from_population
#print axioms fixed_slice_weighted_energy_tail
#print axioms actual_degree_abs_from_sample_energy
end
end JSP960.CriticalQuery.FixedSample

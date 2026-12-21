module

public import CriticalQueryTrueResidualForestNativeCoreCatalog
public import CriticalQueryTrueResidualForestNativeInducedCoreRing
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem forest_perron_cycle_telescopes (G : SimpleGraph V) (lam : ℝ) (φ : V → ℝ)
    (hφ : ∀ x,φ x ≠ 0) {n : ℕ} [NeZero n] (g : Fin n → V) :
    forestCyclicTapeWeight (forestPerronTransition (forestAdjMatrix G) lam φ) g =
      forestCyclicTapeWeight (forestAdjMatrix G) g / lam^n := by
  classical
  have hperm :
      (∏ i : Fin n, φ (g (i+1))) = ∏ i : Fin n, φ (g i) := by
    exact Fintype.prod_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  have hprod : (∏ i : Fin n, φ (g i)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _ => hφ (g i))
  simp only [forestCyclicTapeWeight,forestPerronTransition,prod_div_distrib,prod_mul_distrib,
    hperm,prod_const,card_univ,Fintype.card_fin]
  exact mul_div_mul_right _ _ hprod

theorem forest_core_catalog_doob_weight (G : SimpleGraph V) (lam : ℝ) (φ : V → ℝ)
    (hφ : ∀ x,φ x ≠ 0) (m : ℕ) (hm : 3 ≤ m+2) :
    (∑ g : (Fin (m+2) → V), if forestInducedTape G g then
      forestCyclicTapeWeight (forestPerronTransition (forestAdjMatrix G) lam φ) g else 0) =
    ((2*(m+2)*(forestCoreCatalogLength G (m+2)).card : ℕ) : ℝ) / lam^(m+2) := by
  classical
  simp only [forest_perron_cycle_telescopes G lam φ hφ]
  have he (g : Fin (m+2) → V) :
      (if forestInducedTape G g then forestCyclicTapeWeight (forestAdjMatrix G) g / lam^(m+2) else 0) =
      (if forestInducedTape G g ∧ ∀ i,G.Adj (g i) (g (i+1)) then (1:ℝ) else 0) / lam^(m+2) := by
    by_cases hi : forestInducedTape G g
    · by_cases ha : ∀ i,G.Adj (g i) (g (i+1))
      · simp [hi,ha,forestCyclicTapeWeight,forestAdjMatrix]
      · push_neg at ha
        obtain ⟨i,h⟩ := ha
        have hzero : forestCyclicTapeWeight (forestAdjMatrix G) g = 0 :=
          prod_eq_zero (mem_univ i) (by simp [forestAdjMatrix,h])
        simp [hi,hzero,show ¬∀ i,G.Adj (g i) (g (i+1)) from fun hA => h (hA i)]
    · simp [hi]
  simp_rw [he]
  rw [← sum_div, forest_core_catalog_oriented_count G m hm, ← sum_filter]
  simp

theorem forest_core_catalog_intensity_from_ring (G : SimpleGraph V) (lam : ℝ) (φ : V → ℝ)
    (hlam : 0 < lam) (hφ : ∀ x,φ x ≠ 0) (m : ℕ) (hm : 3 ≤ m+2)
    (q E : ℝ) (hq : 0 ≤ q)
    (h : |(∑ g : (Fin (m+2) → V), if forestInducedTape G g then
      forestCyclicTapeWeight (forestPerronTransition (forestAdjMatrix G) lam φ) g else 0)-1|≤E) :
    |q^(m+2)*(forestCoreCatalogLength G (m+2)).card-(q*lam)^(m+2)/(2*(m+2 : ℕ))|≤
      (q*lam)^(m+2)/(2*(m+2 : ℕ))*E := by
  rw [forest_core_catalog_doob_weight G lam φ hφ m hm] at h
  have hqpos : 0 ≤ (q*lam)^(m+2)/(2*(m+2 : ℕ)) := by positivity
  have he :
    q^(m+2)*(forestCoreCatalogLength G (m+2)).card-(q*lam)^(m+2)/(2*(m+2 : ℕ)) =
      (q*lam)^(m+2)/(2*(m+2 : ℕ)) *
        (((2*(m+2)*(forestCoreCatalogLength G (m+2)).card : ℕ) : ℝ) / lam^(m+2)-1) := by
    have hL : lam^(m+2) ≠ 0 := pow_ne_zero _ hlam.ne'
    have hM : ((m+2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_pow]
    push_cast
    field_simp
    ring
  rw [he,abs_mul,abs_of_nonneg hqpos]
  exact mul_le_mul_of_nonneg_left h hqpos

#print axioms forest_core_catalog_doob_weight
#print axioms forest_core_catalog_intensity_from_ring
end
end JSP960.CriticalQuery.FixedSample

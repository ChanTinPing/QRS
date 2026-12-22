module

public import CriticalQuerySparsePoissonization
public import CriticalQueryHellingerProjection
@[expose] public section

/-!
# A common Poisson overflow projection does not increase Hellinger distance.
Both exact infinite distributions are compared on the same finite report.
The proof controls the full overflow atom by Cauchy--Schwarz on the tail.
-/
namespace JSP960.CriticalQuery.Poissonization
open Finset Predictable
noncomputable section

theorem window_aff_ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    Real.exp (-(√a-√b)^2/2) ≤ aff (window a ha n) (window b hb n) := by
  let A := fun i : ℕ => Poisson.mass a i
  let B := fun i : ℕ => Poisson.mass b i
  let T := fun i : ℕ => √(A i)*√(B i)
  have hA : HasSum A 1 := Poisson.hasSum_mass a
  have hB : HasSum B 1 := Poisson.hasSum_mass b
  have hT : HasSum T (Real.exp (-(√a-√b)^2/2)) := Poisson.affinity_hasSum ha hb
  have hAs : Summable (fun i : ℕ => A (i+n)) := (summable_nat_add_iff n).2 hA.summable
  have hBs : Summable (fun i : ℕ => B (i+n)) := (summable_nat_add_iff n).2 hB.summable
  have hTs : Summable (fun i : ℕ => T (i+n)) := (summable_nat_add_iff n).2 hT.summable
  have hTail : (∑' i : ℕ, T (i+n)) ≤ (√(∑' i : ℕ, A (i+n))) * √(∑' i : ℕ, B (i+n)) :=
    hTs.tsum_le_of_sum_le fun s => by
      calc
        _ ≤ √(∑ i ∈ s, A (i+n)) * √(∑ i ∈ s, B (i+n)) :=
          Real.sum_sqrt_mul_sqrt_le s (fun i => Poisson.mass_nonneg ha _) (fun i => Poisson.mass_nonneg hb _)
        _ ≤ _ :=
          mul_le_mul (Real.sqrt_le_sqrt (hAs.sum_le_tsum s (fun i _ => Poisson.mass_nonneg ha _)))
            (Real.sqrt_le_sqrt (hBs.sum_le_tsum s (fun i _ => Poisson.mass_nonneg hb _)))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hAt : (∑' i : ℕ, A (i+n)) = 1 - ∑ i ∈ range n, A i := by
    have h := hA.summable.sum_add_tsum_nat_add n
    rw [hA.tsum_eq] at h
    linarith
  have hBt : (∑' i : ℕ, B (i+n)) = 1 - ∑ i ∈ range n, B i := by
    have h := hB.summable.sum_add_tsum_nat_add n
    rw [hB.tsum_eq] at h
    linarith
  have hTt := hT.summable.sum_add_tsum_nat_add n
  rw [hT.tsum_eq] at hTt
  rw [hAt,hBt] at hTail
  rw [aff,Fintype.sum_option]
  change Real.exp (-(√a-√b)^2/2) ≤
    √(1 - ∑ i : Fin n, A i.val) * √(1 - ∑ i : Fin n, B i.val) +
        ∑ i : Fin n, T i.val
  simp only [Fin.sum_univ_eq_sum_range]
  linarith

/-- Marked Poisson bin error is at most the absolute rate error, including
bins whose reference or real intensity is exactly zero. -/
theorem window_hsq_le_abs (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    hsq (window a ha n) (window b hb n) ≤ |a-b| := by
  apply le_trans _ (Poisson.cost_le_abs ha hb)
  rw [hsq_aff,Poisson.cost]
  linarith [window_aff_ge a b ha hb n]

/-- When a bin's rate stays above h>0, squared mean error is sufficient. -/
theorem window_hsq_le_quadratic (a b h : ℝ) (h0 : 0 < h) (ha : h ≤ a) (hb : h ≤ b) (n : ℕ) :
    hsq (window a (h0.le.trans ha) n) (window b (h0.le.trans hb) n) ≤ (a-b)^2/(4*h) := by
  apply le_trans _ (Poisson.cost_le_quadratic h0 ha hb)
  rw [hsq_aff,Poisson.cost]
  linarith [window_aff_ge a b (h0.le.trans ha) (h0.le.trans hb) n]


/-- Independent coordinates may have unrelated nonnegative means. -/
def productLaw {X : Type*} [Fintype X] : (d : ℕ) → (Fin d → FiniteLaw X) → FiniteLaw (Path X d)
  | 0, _ => nilLaw
  | d+1,K => join (K 0) (fun _ => productLaw d (fun i => K i.succ))

theorem hsq_productLaw_le {X : Type*} [Fintype X] (d : ℕ) (K L : Fin d → FiniteLaw X) :
    hsq (productLaw d K) (productLaw d L) ≤ ∑ i, hsq (K i) (L i) := by
  induction d with
  | zero => simp [productLaw,hsq]
  | succ d ih =>
    change hsq (join (K 0) (fun _ => productLaw d (fun i => K i.succ)))
      (join (L 0) (fun _ => productLaw d (fun i => L i.succ))) ≤ _
    rw [hsq_join,Fin.sum_univ_succ,← sum_mul,← aff]
    have hn : 0 ≤ hsq (productLaw d (fun i => K i.succ)) (productLaw d (fun i => L i.succ)) := by
      unfold hsq; positivity
    have hp := mul_le_mul_of_nonneg_right (aff_le_one (K 0) (L 0)) hn
    simp only [one_mul] at hp
    exact add_le_add le_rfl (hp.trans (ih _ _))

/-- Joint Poissonized child/mark comparison for any number of bins. The
zero coordinate is the unmarked count (rates bounded below); marked bins
pay their absolute discrepancy, including empty bins. -/
theorem marked_mean_budget (X : ℕ) (d : ℕ) (a b : Fin (d+1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : ℝ) (h0 : 0 < h) (hua : h ≤ a 0) (hub : h ≤ b 0) :
    hsq (productLaw (d+1) (fun i => window (a i) (ha i) X))
      (productLaw (d+1) (fun i => window (b i) (hb i) X)) ≤
      (a 0-b 0)^2/(4*h) + ∑ i : Fin d, |a i.succ-b i.succ| := by
  apply (hsq_productLaw_le _ _ _).trans
  rw [Fin.sum_univ_succ]
  exact add_le_add (window_hsq_le_quadratic _ _ _ h0 hua hub X)
    (sum_le_sum (fun i _ => window_hsq_le_abs _ _ (ha i.succ) (hb i.succ) X))

#print axioms marked_mean_budget

#print axioms window_aff_ge
#print axioms window_hsq_le_abs
#print axioms window_hsq_le_quadratic
end
end JSP960.CriticalQuery.Poissonization


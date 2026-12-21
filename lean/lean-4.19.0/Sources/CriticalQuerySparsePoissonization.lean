module

public import CriticalQueryFiniteKL
public import CriticalQueryPoissonHellinger
@[expose] public section

/-!
# Sparse site Poissonization with a genuine overflow atom
A finite window keeps counts 0,...,N-1 and puts the entire remaining
probability into the overflow atom. There is no renormalization or discarded
tail. Bernoulli reports the same alphabet, supported solely on counts 0,1.
-/
namespace JSP960.CriticalQuery.Poissonization
open Finset Predictable FixedSample
noncomputable section

def window (q : ℝ) (hq : 0 ≤ q) (n : ℕ) : FiniteLaw (Option (Fin n)) where
  mass
    | .none => 1 - ∑ i : Fin n, Poisson.mass q i.val
    | .some i => Poisson.mass q i.val
  nonneg w := by
    cases w with
    | none =>
      apply sub_nonneg.mpr
      rw [Fin.sum_univ_eq_sum_range]
      exact sum_le_hasSum _ (fun i _ => Poisson.mass_nonneg hq i) (Poisson.hasSum_mass q)
    | some i => exact Poisson.mass_nonneg hq i.val
  total := by
    rw [Fintype.sum_option]
    dsimp only
    ring

theorem window_pos (q : ℝ) (hq : 0 < q) (n : ℕ) (w : Option (Fin n)) :
    0 < (window q hq.le n).mass w := by
  cases w with
  | none =>
    change 0 < 1 - ∑ i : Fin n, Poisson.mass q i.val
    rw [Fin.sum_univ_eq_sum_range]
    have hh := sum_le_hasSum (insert n (range n))
      (fun i _ => Poisson.mass_nonneg hq.le i) (Poisson.hasSum_mass q)
    rw [sum_insert (by simp)] at hh
    have hp : 0 < Poisson.mass q n := by unfold Poisson.mass; positivity
    linarith
  | some i => change 0 < Poisson.mass q i.val; unfold Poisson.mass; positivity

def bitWindow (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (n : ℕ) :
    FiniteLaw (Option (Fin (n+2))) where
  mass
    | .none => 0
    | .some i => if i.val = 0 then 1-q else if i.val = 1 then q else 0
  nonneg w := by
    cases w with
    | none => exact le_rfl
    | some i => dsimp; split_ifs <;> linarith
  total := by
    rw [Fintype.sum_option,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp

theorem bitWindow_KL (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (n : ℕ) :
    KL (bitWindow q h0.le h1.le n) (window q h0.le (n+2)) ≤ q^2 := by
  rw [KL,Fintype.sum_option,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have hm0 : Poisson.mass q 0 = Real.exp (-q) := by simp [Poisson.mass]
  have hm1 : Poisson.mass q 1 = Real.exp (-q) * q := by simp [Poisson.mass]
  simp only [bitWindow,window,Fin.val_zero,Fin.val_succ,Fin.val_succ,zero_add,
    Nat.succ_ne_zero,Nat.reduceAdd,hm0,hm1,if_true,if_false]
  have hRest (i : Fin n) : ¬ i.val + 1 + 1 = 1 := by omega
  simp only [hRest, xlog, if_pos rfl, sum_const_zero, add_zero, zero_add]
  have ha : 0 < 1-q := by linarith
  rw [if_neg ha.ne',if_neg h0.ne',Real.log_div ha.ne' (Real.exp_ne_zero _),
    Real.log_div h0.ne' (mul_ne_zero (Real.exp_ne_zero _) h0.ne'),
    Real.log_mul (Real.exp_ne_zero _) h0.ne',Real.log_exp]
  simp only [if_true,if_false,if_pos rfl,sum_const_zero,add_zero,zero_add]
  have hh := Real.log_le_sub_one_of_pos ha
  have hg := mul_le_mul_of_nonneg_left hh ha.le
  nlinarith

/-- The full product budget over an arbitrary number of labels is paid once
per label, not once per category. A deterministic sum-within-category
projection can only reduce the resulting event-TV. -/
theorem sparse_site_product_hsq (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (n m : ℕ) :
    hsq (pathLaw (fun _ => bitWindow q h0.le h1.le n) [] m)
      (pathLaw (fun _ => window q h0.le (n+2)) [] m) ≤ m*q^2 := by
  let p := bitWindow q h0.le h1.le n
  let r := window q h0.le (n+2)
  have hr : ∀ w, 0 < r.mass w := window_pos q h0 _
  have hl (h : List (Option (Fin (n+2)))) :
      expectedLocalKL (fun _ => p) (fun _ => r) h m = m*KL p r := by
    clear hr
    induction m generalizing h with
    | zero => simp [expectedLocalKL]
    | succ l ih =>
      simp only [expectedLocalKL,ih,← sum_mul,p.total,one_mul,Nat.cast_succ]
      ring
  apply (hsq_le_KL _ _ (positive_pathLaw _ (fun _ => hr) [] m)).trans
  rw [KL_pathLaw _ _ (fun _ => hr),hl]
  exact mul_le_mul_of_nonneg_left (bitWindow_KL q h0 h1 n) (by positivity)

#print axioms window_pos
#print axioms bitWindow_KL
#print axioms sparse_site_product_hsq
end
end JSP960.CriticalQuery.Poissonization


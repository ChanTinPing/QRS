module

public import ZigzagForcedContactWindow
public import ZigzagFairEdgeSquare
@[expose] public section

/-! Pointwise cases for comparing the ordered retained covariance with
the fair edge-intensity square. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

def covarianceRetained (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ) (s t : Label n b) : ℝ :=
  if s ≠ t ∧ retained R s ∧ retained R t then taggedCovariance R θ z s t else 0

def fairSharedPairs (z : Label n b → ℝ) (s t : Label n b) : ℝ :=
  ((pairOverlap s t).choose 2:ℝ)*fairTagged z s*fairTagged z t

def retainedCovarianceError (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ) (s t : Label n b) : ℝ :=
  |covarianceRetained R θ z s t-fairSharedPairs z s t|

theorem covarianceRetained_nonneg (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) (lt : ∀ s, z s < 1) (s t : Label n b) :
    0 ≤ covarianceRetained R θ z s t := by
  unfold covarianceRetained
  split
  · rename_i h
    exact (taggedCovariance_bounds R θ z nn lt h.1).1
  · rfl

theorem retainedCovarianceError_diag (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ) (s : Label n b) :
    retainedCovarianceError R θ z s s = (b.choose 2:ℝ)*(fairTagged z s)^2 := by
  have e : pairOverlap s s = b := by rw [pairOverlap,inter_self,(mem_powersetCard.mp s.property).2]
  unfold retainedCovarianceError covarianceRetained fairSharedPairs
  simp only [ne_eq,not_true_eq_false,false_and,ite_false,zero_sub,abs_neg,e]
  rw [show (b.choose 2:ℝ)*fairTagged z s*fairTagged z s = (b.choose 2:ℝ)*(fairTagged z s)^2 by ring]
  exact abs_of_nonneg (by positivity)

theorem retainedCovarianceError_disjoint (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (s t : Label n b) (h : pairOverlap s t < 2) :
    retainedCovarianceError R θ z s t = 0 := by
  have zc := Nat.choose_eq_zero_of_lt h
  have e : inside s.val ∩ inside t.val = ∅ := by
    apply card_eq_zero.mp
    rw [← inside_inter,inside_size,← pairOverlap,zc]
  have c := taggedCovariance_disjoint R θ z s t (by rw [e,empty_sdiff])
  simp [retainedCovarianceError,covarianceRetained,fairSharedPairs,zc,c]

theorem retainedCovarianceError_untouched (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    {s t : Label n b} (neq : s ≠ t) (hs : Disjoint (inside s.val) R) (ht : Disjoint (inside t.val) R)
    (two : pairOverlap s t = 2) :
    retainedCovarianceError R θ z s t = |taggedCovariance R θ z s t-fairTagged z s*fairTagged z t| := by
  have r (u : Label n b) (h : Disjoint (inside u.val) R) : retained R u := by
    unfold retained
    rw [disjoint_iff_inter_eq_empty.mp h,card_empty]
    omega
  simp [retainedCovarianceError,covarianceRetained,fairSharedPairs,neq,r s hs,r t ht,two]

theorem retainedCovarianceError_two_le (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    {η zmax : ℝ} (zn : 0 ≤ zmax) (hη : 0 ≤ η) (small : η*(2*b.choose 2) ≤ 1)
    (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η) (nn : ∀ s, 0 ≤ z s ∧ z s ≤ zmax ∧ z s < 1)
    {s t : Label n b} (two : pairOverlap s t = 2) :
    retainedCovarianceError R θ z s t ≤ (8*exp 1+1)*(zmax/(2:ℝ)^(b.choose 2))^2 := by
  let q := (2:ℝ)^(b.choose 2)
  have m (u : Label n b) : 0 ≤ z u/q := by unfold q; positivity [(nn u).1]
  have ml (u : Label n b) : z u/q ≤ zmax/q := div_le_div_of_nonneg_right (nn u).2.1 (by unfold q; positivity)
  have W : fairSharedPairs z s t = z s/q*(z t/q) := by simp [fairSharedPairs,fairTagged,two,q]
  have Wn : 0 ≤ fairSharedPairs z s t := by rw [W]; exact mul_nonneg (m s) (m t)
  have Wl : fairSharedPairs z s t ≤ (zmax/q)^2 := by
    rw [W,pow_two]
    exact mul_le_mul (ml s) (ml t) (m t) (by unfold q; positivity)
  have cn := covarianceRetained_nonneg R θ z (fun u => (nn u).1) (fun u => (nn u).2.2) s t
  have cl : covarianceRetained R θ z s t ≤ (8*exp 1)*(zmax/q)^2 := by
    unfold covarianceRetained
    by_cases h : s ≠ t ∧ retained R s ∧ retained R t
    · rw [ite_eq_left h]
      have p := taggedPair_le R θ z (fun u => (nn u).1) hη field h.2.1 h.2.2
      rw [neighborMass,two] at p
      norm_num at p
      refine ((taggedCovariance_bounds R θ z (fun u => (nn u).1) (fun u => (nn u).2.2) h.1).2.trans p).trans ?_
      calc
        _ = (8*exp (η*(2*b.choose 2)))*(z s/q)*(z t/q) := by unfold q; ring
        _ ≤ (8*exp 1)*(zmax/q)*(zmax/q) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr small) (by norm_num))
            (ml s) (m s) (by positivity)) (ml t) (m t) (by unfold q; positivity)
        _ = _ := by ring
    · rw [ite_eq_right h]
      positivity
  unfold retainedCovarianceError
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg cn,abs_of_nonneg Wn]
  exact (add_le_add cl Wl).trans_eq (by ring)

theorem retainedCovarianceError_large_le (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) (lt : ∀ s, z s < 1) (s t : Label n b) :
    retainedCovarianceError R θ z s t ≤
      (if s ≠ t ∧ retained R s ∧ retained R t then taggedPair R θ z s t else 0)+
        (b.choose 2:ℝ)*fairTagged z s*fairTagged z t := by
  have wn : 0 ≤ fairSharedPairs z s t := by unfold fairSharedPairs fairTagged; positivity [nn s,nn t]
  have c : pairOverlap s t ≤ b := by
    unfold pairOverlap
    refine (card_le_card inter_subset_left).trans_eq ?_
    exact (mem_powersetCard.mp s.property).2
  have h := covarianceRetained_nonneg R θ z nn lt s t
  unfold retainedCovarianceError
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg h,abs_of_nonneg wn]
  apply add_le_add
  · unfold covarianceRetained
    split
    · rename_i e
      exact (taggedCovariance_bounds R θ z nn lt e.1).2
    · exact le_rfl
  · unfold fairSharedPairs
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.choose_mono 2 c)) (by unfold fairTagged; positivity [nn s]))
      (by unfold fairTagged; positivity [nn t])

end Response.Zigzag.Replica.FibreRepair

module

public import ZigzagPosMomScore
@[expose] public section

/-! Exact cancellation scales for the two local charges on a
common vertex set of size c. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

variable {x c b f k : ℕ}

def localT (x f : ℕ) := (f:ℝ)/(ER.pairs x).card
def localBase (x c b f k : ℕ) :=
  (c.choose 2:ℝ)*(localT x f)^2 + (topTilt x k b)^2*expected c b
def localCeil (x b k : ℕ) := 4*(b:ℝ)^2 + topPoissonMean x k b
def localDiff (x b k : ℕ) :=
  localSwing b (4*((b:ℝ)/x)) (topTilt x k b)

theorem localT_nonneg (x f : ℕ) : 0 ≤ localT x f := by unfold localT; positivity
theorem localTilt_nonneg (x k b : ℕ) : 0 ≤ topTilt x k b := by
  unfold topTilt topPoissonMean
  positivity

theorem localT_le (hx : 2 ≤ x) (hf : (f:ℝ) ≤ (x:ℝ)*b) :
    localT x f ≤ 4*((b:ℝ)/x) := by
  unfold localT
  have h := highEdgeTilt_le hx hf
  rw [mul_div_assoc] at h
  linarith only [h]

theorem localTilt_eq (x k b : ℕ) :
    topTilt x k b = (k:ℝ)/expected x b := by
  rw [topTilt,topPoissonMean_expected]
  by_cases e : k = 0
  · simp [e]
  field_simp

theorem localBase_eq (x c b f k : ℕ) :
    localBase x c b f k = localBench x c b f k (localT x f) (topTilt x k b) := by
  have e : (ER.pairs x).card = x.choose 2 := by
    have h := inside_size (univ : Block x)
    simpa only [inside,univ_product_univ,card_univ,Fintype.card_fin,ER.pairs] using h
  unfold localBase localBench
  rw [localTilt_eq]
  unfold localT expected
  rw [e,div_div_eq_mul_div]
  by_cases h : x.choose b = 0
  · simp [h]
    ring
  have hp : (x.choose b:ℝ) ≠ 0 := by exact_mod_cast h
  congr 1
  · ring
  · field_simp

theorem localBase_bounds (cx : c ≤ x) (hx : 2 ≤ x) (hf : (f:ℝ) ≤ (x:ℝ)*b) :
    0 ≤ localBase x c b f k ∧ localBase x c b f k ≤ localCeil x b k := by
  have tn := localT_nonneg x f
  have bn := localTilt_nonneg x k b
  rw [localBase_eq]
  have one (d : ℕ) : (c.choose d:ℝ)/x.choose d ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.choose_le_choose _ cx)) (by positivity)
  unfold localBench localCeil
  refine ⟨by positivity,add_le_add ?_ ?_⟩
  · refine (mul_le_mul (localT_le hx hf)
      ((mul_le_mul_of_nonneg_left (one 2) (Nat.cast_nonneg f)).trans_eq (mul_one _))
      (by positivity) (by positivity)).trans ?_
    have xp : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    exact (mul_le_mul_of_nonneg_left hf (show 0 ≤ 4*((b:ℝ)/x) by positivity)).trans_eq (by field_simp)
  · refine (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (one b) (Nat.cast_nonneg k)).trans_eq (mul_one _)) bn).trans_eq ?_
    rw [localTilt_eq,topPoissonMean_expected]
    ring

theorem localDiff_bound (hx : 2 ≤ x) (hf : (f:ℝ) ≤ (x:ℝ)*b) (k : ℕ) :
    localSwing b (localT x f) (topTilt x k b) ≤ localDiff x b k := by
  exact add_le_add (mul_le_mul_of_nonneg_right (localT_le hx hf) (by positivity)) le_rfl

theorem local_exp_sum {n : ℕ} {P : Finset (Block n)} {V C : Block n}
    (cv : C ⊆ V) (pv : ∀ D ∈ P, D ⊆ V)
    (pd : (P : Set (Block n)).PairwiseDisjoint id) (cap : ∀ D ∈ P, D.card ≤ b)
    (hb : 2 ≤ b) (hx : b ≤ x) (vx : V.card = x) (pf : (internal P).card = f)
    (pk : (topBlocks P b).card = k) (hf : (f:ℝ) ≤ (x:ℝ)*b) :
    (∑ σ : Equiv.Perm V, exp (localBase x C.card b f k -
      localScore (Slots.rename σ.symm P) C b (localT x f) (topTilt x k b))) ≤
      exp (localDiff x b k*localCeil x b k)*x.factorial := by
  have x2 := hb.trans hx
  have cx := (card_le_card cv).trans_eq vx
  have u := localScore_exp_bound cv pv pd cap hb (localT_nonneg x f) (localTilt_nonneg x k b)
  dsimp only at u
  rw [vx,pf,pk,← localBase_eq] at u
  have ne : 0 ≤ localDiff x b k := by
    have := localTilt_nonneg x k b
    unfold localDiff localSwing
    positivity
  have ⟨a,h⟩ := localBase_bounds (k:=k) cx x2 hf
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm V))] at u
  exact u.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul (localDiff_bound x2 hf k) h a ne)) (by positivity))

#print axioms local_exp_sum

end Response.Zigzag.Replica.FibreRepair

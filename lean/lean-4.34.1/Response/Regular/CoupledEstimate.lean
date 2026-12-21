module

public import Response.Regular.Coupling
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}

def weightedSize (k n : ℕ) (p L u : ℝ) :=
  let M := firstBound k n p
  let N := secondBound k n p
  (8*(2*(2*u)+4*N) + 2/L*(N+M) + 4*exp L*M^2)/(n:ℝ)^2

theorem coupled_displacement {p L u : ℝ} (hp : 0 < p) (small : Fintype.card C*p < 1)
    (ht : 3*p ≤ 1) (hz : 0 < Z p (Fintype.card C) (d+1)) (hl : 2 ≤ L)
    (ν : TwoWords C d → ℝ) (pos : ∀ x, 0 ≤ ν x) (c : Coupling p ν)
    (cap : ∀ a : Option C,
      (∑ i : GoodWord C (d+1), starLaw p i.val*(if signal i.val = a then 1 else 0)) ≤ u)
    (b : Labels C) :
    (∑ x, clipWeight L (ν x) (pairedLaw p x) (near (centres x) b) *
      (move (centres x) b (wordMasks x))^2) ≤ weightedSize (Fintype.card C) (d+1) p L u := by
  have nn (x : TwoWords C d) : 0 < pairedLaw p x :=
    mul_pos (good_positive hp small hz x.1) (good_positive hp small hz x.2)
  have fst (a) := (centre_slice c hz a).1.trans_le
    (mul_le_mul_of_nonneg_left (cap a) (show (0:ℝ) ≤ 2 by norm_num))
  have snd (a) := (centre_slice c hz a).2.trans_le
    (mul_le_mul_of_nonneg_left (cap a) (show (0:ℝ) ≤ 2 by norm_num))
  have g := singleton_moment ν (pairedLaw p) centres wordMasks hl
    (show 0 < ((d+1:ℕ):ℝ) by positivity) pos nn fst snd
    (M:=firstBound (Fintype.card C) (d+1) p) (N:=secondBound (Fintype.card C) (d+1) p)
  obtain ⟨m,n⟩ := good_moments hp.le small.le ht hz
  have ml := mul_le_mul_of_nonneg_left m (show (0:ℝ) ≤ 2 by norm_num)
  have nl := mul_le_mul_of_nonneg_left n (show (0:ℝ) ≤ 2 by norm_num)
  have t : 0 ≤ ∑ i : GoodWord C (d+1), starLaw p i.val*countChange i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (good_positive hp small hz i).le
      (by unfold countChange marks; exact Finset.sum_nonneg fun j _ => by split <;> norm_num)
  have cross := (independent_moment p (countChange (C:=C) (d:=d)) countChange).trans_le
    ((mul_self_le_mul_self t m).trans_eq (sq _).symm)
  let F := fun i : GoodWord C (d+1) => countChange i*(countChange i-1)
  exact g ((coupled_moment c countChange).trans_le ml) cross
    ((coupled_moment c F).trans_le nl) ((coupled_moment (independent_coupling hz) F).trans_le nl) b

end Response.Regular

module

public import ZigzagRepairNextHigh
@[expose] public section

/-! One-sided restriction and first-moment loss. The test depends only on
the current partition and graph, before a second term has been chosen. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {P : Finset (Block n)} {g m : ℕ} {D θ β : ℝ}

def Good (P : Finset (Block n)) (b g m : ℕ) (D : ℝ) (X : Graph n) : Prop :=
  middle P b g m X < 1 ∧ many P b g X < 1 ∧ single P X ≤ D^5

theorem count_nn (A : Finset (Block n)) (X : Graph n) : 0 ≤ countIn A X :=
  sum_nonneg fun _ _ => by unfold Zigzag.miss; split <;> norm_num

theorem count_hit {A : Finset (Block n)} {U : Block n} {X : Graph n} (h : U ∈ A)
    (hx : Disjoint X.val (inside U)) : 1 ≤ countIn A X := by
  have hit := single_le_sum (f:=fun A => Zigzag.miss (inside A) X)
    (fun _ _ => by unfold Zigzag.miss; split <;> norm_num) h
  rw [Zigzag.miss,ite_eq_left hx] at hit
  exact hit

theorem keep_loss (V : Block n) (c : ℕ) (ht : 0 ≤ θ) (hp : 0 ≤ β)
    (h : Geometry n b g m D) (s : Shape P b g) (A : Graph n → Prop) :
    finiteMean (clipped P V c θ β A) - 4/D ≤
      finiteMean (clipped P V c θ β (fun X => A X ∧ Good P b g m D X)) := by
  let p := patchDensity P V c θ β
  let z := clipped P V c θ β A
  let w := clipped P V c θ β (fun X => A X ∧ Good P b g m D X)
  have dp := h.dp
  have point (X : Graph n) :
      z X - w X ≤ p X * middle P b g m X + p X * many P b g X + (p X * single P X)/D^5 := by
    have nn : 0 ≤ p X := patchDensity_nonneg ..
    have hm : 0 ≤ middle P b g m X := sum_nonneg fun _ _ => count_nn _ _
    have ht : 0 ≤ many P b g X := sum_nonneg fun _ _ => sum_nonneg fun _ _ => count_nn _ _
    have hs : 0 ≤ single P X := sum_nonneg fun _ _ => add_nonneg (count_nn _ _) (count_nn _ _)
    have h0 := mul_nonneg nn hm
    have h1 := mul_nonneg nn ht
    have h2 := div_nonneg (mul_nonneg nn hs) (pow_nonneg dp.le 5)
    by_cases a : A X
    · by_cases good : Good P b g m D X
      · have e : z X = w X := by simp [z,w,clipped,a,good]
        rw [e,sub_self]
        exact add_nonneg (add_nonneg h0 h1) h2
      have e : z X - w X = p X := by simp [z,w,clipped,p,a,good]
      rw [e]
      unfold Good at good
      push Not at good
      by_cases l : middle P b g m X < 1
      · by_cases r : many P b g X < 1
        · have ad : p X ≤ (p X * single P X)/D^5 := (le_div_iff₀ (by positivity)).mpr
            (mul_le_mul_of_nonneg_left (good l r).le nn)
          exact ad.trans (le_add_of_nonneg_left (add_nonneg h0 h1))
        exact ((le_mul_of_one_le_right nn (not_lt.mp r)).trans
          (le_add_of_nonneg_left h0)).trans (le_add_of_nonneg_right h2)
      exact ((le_mul_of_one_le_right nn (not_lt.mp l)).trans
        (le_add_of_nonneg_right h1)).trans (le_add_of_nonneg_right h2)
    have e : z X - w X = 0 := by simp [z,w,clipped,a]
    rw [e]
    exact add_nonneg (add_nonneg h0 h1) h2
  have loss : finiteMean z - finiteMean w ≤
      (1/D+1/D)+(2*D^3)/D^5 := by
    have total := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun X _ => point X)
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Graph n)))
    rw [sum_sub_distrib,sub_div,sum_add_distrib,sum_add_distrib,add_div,add_div,← sum_div,
      div_right_comm (∑ X, p X * single P X)] at total
    exact total.trans (add_le_add (add_le_add (middle_bound V c ht hp h s)
      (many_bound V c ht hp h s)) (div_le_div_of_nonneg_right (single_bound V c ht hp h s)
        (by positivity)))
  have ra : (1/D+1/D)+(2*D^3)/D^5 ≤ 4/D := by
    field_simp
    nlinarith [h.one]
  change finiteMean z - 4/D ≤ finiteMean w
  linarith only [loss,ra]

#print axioms keep_loss
end Witness

end Response.Zigzag.Replica.FibreRepair

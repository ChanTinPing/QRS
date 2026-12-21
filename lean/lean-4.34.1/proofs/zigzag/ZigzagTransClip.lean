module

public import ZigzagTransLaw
public import ZigzagRepairNextScreen
@[expose] public section

/-! One-sided witness tests and truncation on the conditional graph.
The logarithmic cutoff only enters through the ratio of the two
unnormalised first moments, for W and W². -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}

variable {P : Finset (Block n)} {g m c : ℕ} {D L : ℝ}

def legal (Y : Finset (Label n b)) (S : Block n) := (inside S ∩ Zigzag.holes Y).card ≤ 1

def keep (Y : Finset (Label n b)) (P : Finset (Block n)) (c g m : ℕ) (D L : ℝ)
    (w : Graph n → ℝ) (X : Graph n) :=
  Witness.Screen (legal Y) P c g m D X ∧ w X ≤ L

def clipped (Y : Finset (Label n b)) (P : Finset (Block n)) (c g m : ℕ) (D L : ℝ)
    (w : Graph n → ℝ) (X : Graph n) :=
  if keep Y P c g m D L w X then law Y (internal P) w X else 0

theorem clip_nn (hw : ∀ X, 0 ≤ w X) :
    0 ≤ clipped Y P c g m D L w X := by
  unfold clipped
  split
  · exact law_nonneg hw _ _ _
  exact le_rfl

theorem clip_le (hw : ∀ X, 0 ≤ w X) :
    clipped Y P c g m D L w X ≤ law Y (internal P) w X := by
  unfold clipped
  split
  · exact le_rfl
  exact law_nonneg hw _ _ _

theorem clip_mem (h : clipped Y P c g m D L w X ≠ 0) :
    keep Y P c g m D L w X ∧ seen X b = Y ∧ Disjoint X.val (internal P) := by
  unfold clipped at h
  split at h
  · exact ⟨by assumption, law_support h⟩
  contradiction

def tailCost (Y : Finset (Label n b)) (E : ER.Edges n) (w : Graph n → ℝ) (L : ℝ) :=
  norm Y E (fun X => w X ^ 2) / (norm Y E w * L)

theorem clip_first (hw : ∀ X, 0 ≤ w X) (mono : ∀ X Z : Graph n, X.val ⊆ Z.val → w X ≤ w Z)
    (hn : 0 < norm Y (internal P) w) (hl : 0 < L)
    (h : Witness.Geometry n c g m D) (s : Witness.Shape P c g) :
    1 - (8/D + tailCost Y (internal P) w L) ≤
      ∑ X, clipped Y P c g m D L w X := by
  have input : Witness.Input P (legal Y) (law Y (internal P) w) :=
    ⟨law_nonneg hw Y _,fun U hh => one_hole hw mono Y _ U hh⟩
  have loss := input.screen_loss h s
  let E := internal P
  let A := Witness.Screen (legal Y) P c g m D
  have point (X : Graph n) :
      law Y E w X ≤ clipped Y P c g m D L w X +
        (if A X then 0 else law Y E w X) +
        raw Y E (fun Z => w Z ^ 2) X / (norm Y E w * L) := by
    have hn' : 0 ≤ raw Y E (fun Z => w Z ^ 2) X / (norm Y E w * L) :=
      div_nonneg (raw_nonneg (fun Z => sq_nonneg (w Z)) _ _ _) (mul_pos hn hl).le
    by_cases ha : A X
    · rw [ite_eq_left ha,add_zero]
      by_cases hh : w X ≤ L
      · rw [clipped,ite_eq_left ⟨ha,hh⟩]
        exact le_add_of_nonneg_right hn'
      apply le_add_of_nonneg_of_le (clip_nn hw)
      have h' : 0 < norm Y E w := hn
      rw [law,div_le_div_iff₀ h' (mul_pos h' hl)]
      unfold raw
      split
      · dsimp only
        rw [show w X * (norm Y E w * L) = (w X * L) * norm Y E w by ring, sq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (not_le.mp hh).le (hw X)) h'.le
      simp
    rw [ite_eq_right ha]
    exact (le_add_of_nonneg_left (clip_nn hw)).trans (le_add_of_nonneg_right hn')
  have hp := sum_le_sum (s := univ) fun X _ => point X
  rw [law_total hn,sum_add_distrib,sum_add_distrib,← sum_div] at hp
  change 1 ≤ _ + _ + tailCost Y (internal P) w L at hp
  unfold A E at hp
  linarith only [loss,hp]
#print axioms clip_first

end Response.Zigzag.Replica.FibreRepair.Transition
end

module

public import ZigzagTransLikelihood
@[expose] public section

/-! Exact cancellation of the edge terms, including the mixed tilt
on the intersection of two different residual vertex sets. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}



def commonFree (Y : Finset (Label n b)) (E F : ER.Edges n) :=
  (E \ Zigzag.holes Y) ∩ (F \ Zigzag.holes Y)

def correction (Y : Finset (Label n b)) (E F : ER.Edges n) (t u : EdgeField n) :=
  -((∑ e ∈ F \ (E ∪ Zigzag.holes Y), t e) + (∑ e ∈ E \ (F ∪ Zigzag.holes Y), u e))/2 +
    ∑ e ∈ ER.pairs n, t e*u e/4

theorem separated (E F H : ER.Edges n) (t : EdgeField n) :
    ∑ e ∈ (E ∪ F) ∪ H, t e = (∑ e ∈ F \ (E ∪ H), t e) + ∑ e ∈ E ∪ H, t e := by
  have eq : ((E ∪ F) ∪ H) \ (E ∪ H) = F \ (E ∪ H) := by
    ext; simp; tauto
  have h := sum_sdiff (f := t)
    (show E ∪ H ⊆ (E ∪ F) ∪ H from union_subset_union subset_union_left Subset.rfl)
  rw [eq] at h
  exact h.symm

theorem common_count (Y : Finset (Label n b)) (E F : ER.Edges n) :
    (((E ∪ F) \ Zigzag.holes Y).card:ℝ) =
      ((E \ Zigzag.holes Y).card:ℝ) + ((F \ Zigzag.holes Y).card:ℝ) - (commonFree Y E F).card := by
  apply eq_sub_of_add_eq
  unfold commonFree
  rw [union_sdiff_distrib]
  exact_mod_cast card_union_add_card_inter _ _

theorem cross_identity (Y : Finset (Label n b)) (E F : ER.Edges n) (t u : EdgeField n) :
    exponent Y (E ∪ F) (fun e => t e + u e) - exponent Y E t - exponent Y F u =
      (commonFree Y E F).card*log 2 + correction Y E F t u := by
  have sqs : (∑ e ∈ ER.pairs n, (t e + u e)^2/8) =
      (∑ e ∈ ER.pairs n, (t e)^2/8) + (∑ e ∈ ER.pairs n, (u e)^2/8) +
      (∑ e ∈ ER.pairs n, t e*u e/4) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have right := separated F E (Zigzag.holes Y) u
  rw [union_comm F E] at right
  unfold exponent correction
  rw [common_count,sum_add_distrib,separated,right,sqs,sum_add_distrib]
  ring
#print axioms cross_identity

end Response.Zigzag.Replica.FibreRepair.Transition
end

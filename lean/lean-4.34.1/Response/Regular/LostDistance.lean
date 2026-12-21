module

public import Response.Regular.LostSupport
public import Response.Regular.OverlapLift
@[expose] public section

open Finset Real Response.ER Response.ER.Warning
noncomputable section
namespace Response.Regular
variable {V C : Type} [Fintype V] [DecidableEq C]

def hardVertices (h : V → Option C) := univ.filter fun v => h v ≠ none
def errors (f g : V → Option C) := univ.filter fun v => g v ≠ f v

theorem lost_distance (h j : V → Option C) (σ : Equiv.Perm C) :
    (errors (fun v => (h v).map σ) j).card + (hardVertices h).card ≤
    2*(lostHard h j σ).card + (hardVertices j).card := by
  unfold errors lostHard hardVertices
  simp only [card_filter,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  cases h v <;> cases j v <;> simp
  split <;> norm_num

def lostPart (h : V → Option C) (U : Finset V) (i : C) := U.filter fun v => h v = some i

theorem lost_part_card (h j : V → Option C) (σ : Equiv.Perm C) (i : C) :
    (lostPart h (lostHard h j σ) i).card + histogram (jointMap h j) (some i,some (σ i)) =
      histogram h (some i) := by
  unfold lostPart lostHard
  rw [filter_filter,card_filter,Profile.hist_sum,Profile.hist_sum,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases e : h v = some i
  · simp [jointMap,e]; split <;> simp_all
  · simp [jointMap,e]

theorem lost_part_mass (k : ℝ) (h j : V → Option C) (σ : Equiv.Perm C) (i : C) :
    k * (((lostPart h (lostHard h j σ) i).card:ℝ)/Fintype.card V) +
      hardOverlap k h j i (σ i) = lineMass k h (some i) := by
  unfold hardOverlap measuredOverlap lineMass
  rw [← mul_add,← add_div,← Nat.cast_add,lost_part_card]

end Response.Regular

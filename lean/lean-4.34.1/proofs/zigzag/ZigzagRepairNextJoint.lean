module

public import ZigzagRepairNextPins
@[expose] public section

/-! Two new holes in an unoccupied column cost three slots when
incident and four slots otherwise. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

open Residue Hazard Slots
variable {n b k M : ℕ} {V S D T : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {d : ℝ} {e f : Pair n}


def jointHit (D : Block n) (e f : Pair n) (σ : Equiv.Perm V) :=
  e ∈ inside (land D σ) ∧ f ∈ inside (land D σ)

def jointPrice (e f : Pair n) (p : ℝ) :=
  p^4 + if ¬Disjoint (ends f) (ends e) then p^3 else 0

theorem joint_size (he : e ∈ inside V) (hf : f ∈ inside V) (ne : f ≠ e)
    (u : ¬Disjoint (ends f) (ends e)) : (ends e ∪ ends f).card = 3 := by
  have l := inside_subset _ he
  have r := inside_subset _ hf
  have a : ¬ends f ⊆ ends e := by
    intro h
    have m : (inside (ends e)).card ≤ 1 := by rw [inside_size,end_size l]; decide
    exact ne (card_le_one.mp m f (Cover.mono_inside h (end_inside r)) e (end_inside l))
  have d := card_pos.mpr (sdiff_nonempty.mpr a)
  have z := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp u)
  have y := card_sdiff_add_card_inter (ends f) (ends e)
  have t := card_union_add_card_inter (ends f) (ends e)
  rw [end_size r,end_size l,union_comm] at t
  rw [end_size r] at y
  omega

theorem joint_column (hs : S ⊆ V) (τ : Equiv.Perm V) (dv : D ⊆ V) (cap : D.card ≤ b)
    (he : e ∈ inside V) (hf : f ∈ inside V) (ne : f ≠ e) (hn : 0 < V.card-S.card)
    (zero : pinned S τ D = ∅) :
    (((optionsAt S τ).filter (jointHit D e f)).card:ℝ) ≤
      (V.card-S.card).factorial * jointPrice e f (b/(↑(V.card-S.card):ℝ)) := by
  let T := ends e ∪ ends f
  let A := (optionsAt S τ).filter (jointHit D e f)
  have sub : A ⊆ (optionsAt S τ).filter (fun σ => T ⊆ land D σ) := by
    intro σ h
    obtain ⟨u,a,c⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨u,union_subset (end_sub a) (end_sub c)⟩
  rcases eq_empty_or_nonempty A with z|⟨σ,h⟩
  · unfold A at z
    rw [z,card_empty,Nat.cast_zero,jointPrice]; split <;> positivity
  obtain ⟨m,t⟩ := mem_filter.mp (sub h)
  have dis : Disjoint S T := (disjoint_iff_inter_eq_empty.mpr
    ((pinned_stable (mem_filter.mp m).2 D).trans zero)).mono_right t
  have l := land_bound hs τ dv cap (union_subset (end_sub he) (end_sub hf)) dis hn
  refine (Nat.cast_le.mpr (card_le_card sub)).trans (l.trans (mul_le_mul_of_nonneg_left ?_
    (by positivity)))
  unfold jointPrice
  split
  · rename_i u
    rw [joint_size he hf ne u]
    exact le_add_of_nonneg_left (by positivity)
  rename_i u
  rw [card_union_of_disjoint (not_not.mp u).symm,end_size (inside_subset _ he),
    end_size (inside_subset _ hf),add_zero]

#print axioms joint_column
end Response.Zigzag.Replica.FibreRepair.Transition
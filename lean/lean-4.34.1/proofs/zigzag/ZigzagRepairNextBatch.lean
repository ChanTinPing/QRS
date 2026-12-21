module

public import ZigzagRepairNextDeck
public import ZigzagRepairNextNearby
@[expose] public section

/-! Uniform mass on a same-type menu batch pays at most twice
the mass of its diagonal for near-identity contributions. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Distance

variable {G : Graph n} {m : ℕ} {q : ℕ × ℕ}

theorem batch_row (hb : 50 ≤ b) (hm : 100*m*(b+1) ≤ n)
    (s : Packing (listed G b) b) (u : ((listed G b).card:ℝ)^2 * exp (-1.05*b) ≤ 1/2)
    (i : batch G b m q) :
    nearby (left i.val.1 i.val.2) (fun j : batch G b m q => left j.val.1 j.val.2)
      (fun _ => ((batch G b m q).card:ℝ)⁻¹) ≤ 2 / (batch G b m q).card := by
  let M (j : batch G b m q) := deck j.val
  have v (j : batch G b m q) : Match (listed G b) b (M j) :=
    menu_match hb hm (mem_batch.mp j.property).1
  have same (j l : batch G b m q) : (M j).card = (M l).card := by
    have e : counts j.val = counts l.val :=
      (mem_batch.mp j.property).2.trans (mem_batch.mp l.property).2.symm
    rw [show M j = deck j.val by rfl,show M l = deck l.val by rfl,deck_count,deck_count]
    exact congrArg (fun p : ℕ × ℕ => p.1+p.2) e
  have h := s.row M v (deck_injective.comp Subtype.val_injective) same u i
  simp only [M,residue_deck] at h
  unfold nearby
  rw [←mul_sum,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h (by positivity)

#print axioms batch_row
end Distance

end Response.Zigzag.Replica.FibreRepair

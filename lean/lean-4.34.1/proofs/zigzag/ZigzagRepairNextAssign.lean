module

public import ZigzagRepairNextExtract
public import ZigzagWeightedTopExtraction
import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section

/-! Size-respecting assignment counts for arbitrary common blocks. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {V : Block n} {P Q T : Finset (Block n)} {g m : ℕ} {D : ℝ}

def classes (P : Finset (Block n)) (i : ℕ) := P.filter fun A => A.card = i

def matchingWays (b : ℕ) (Q T : Finset (Block n)) :=
  ∏ i : Fin (b+1), (classes Q i).card.descFactorial (classes T i).card

def sameSizes (Q T : Finset (Block n)) :=
  (univ : Finset (T ↪ Q)).filter fun f => ∀ i, (f i).val.card = i.val.card

theorem sameSizes_card (cap : ∀ A ∈ T, A.card ≤ b) :
    (sameSizes Q T).card ≤ matchingWays b Q T := by
  let code (f : sameSizes Q T) (i : Fin (b+1)) : classes T i ↪ classes Q i :=
    ⟨fun a => ⟨(f.val ⟨a.val,(mem_filter.mp a.property).1⟩).val,
      mem_filter.mpr ⟨(f.val _).property,
        ((mem_filter.mp f.property).2 _).trans (mem_filter.mp a.property).2⟩⟩, by
      intro a c e
      have h : f.val ⟨a.val,(mem_filter.mp a.property).1⟩ =
               f.val ⟨c.val,(mem_filter.mp c.property).1⟩ := Subtype.ext (congrArg (fun k : classes Q i => k.val) e)
      exact Subtype.ext (congrArg (fun k : T => k.val) (f.val.injective h))⟩
  have inj : Function.Injective code := by
    intro f s e
    apply Subtype.ext
    ext a : 1
    let i : Fin (b+1) := ⟨a.val.card,Nat.lt_succ_of_le (cap _ a.property)⟩
    let c : classes T i := ⟨a.val,mem_filter.mpr ⟨a.property,rfl⟩⟩
    exact Subtype.ext (congrArg (fun u => ((u i : classes T i ↪ classes Q i) c).val) e)
  have h := Fintype.card_le_of_injective code inj
  simpa only [Fintype.card_pi,Fintype.card_embedding_eq,Fintype.card_coe,matchingWays] using h

end Witness

end Response.Zigzag.Replica.FibreRepair

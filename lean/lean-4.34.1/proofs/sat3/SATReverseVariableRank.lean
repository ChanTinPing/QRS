module

public import SATReversePortRank
@[expose] public section

noncomputable section
open scoped Classical
open MeasureTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {v : List RouteDigit}

theorem backTag_dropped (sign : Fin n→Bool) (s : Bool) (e : Fin (m+1) → Fin n)
    (he : StrictMono e) (hr : ∀ k,(∃ l,e l=k) ↔ sign k=s)
    (i : Fin m) (j : Fin (m+1)) :
    backTag false sign (e (j.succAbove i)) (e j)=(true,i.val) := by
  have hj := (hr (e j)).mp ⟨j,rfl⟩
  have h := backTag_rank sign (e j) (e ∘ j.succAbove)
    (he.comp (Fin.strictMono_succAbove j)) s (drop_range sign s e he.injective hr j) i
  rw [hj,show decide (s=s)=true by simp] at h
  exact h

theorem backTag_opposite (sign : Fin n→Bool) (s : Bool) (e : Fin m → Fin n)
    (he : StrictMono e) (hr : ∀ k,(∃ l,e l=k) ↔ sign k=s)
    (i : Fin m) (j : Fin n) (hj : sign j ≠ s) :
    backTag false sign (e i) j=(false,i.val) := by
  have h := backTag_rank sign j e he s (fun k => by
    rw [hr]
    exact ⟨fun hk=>⟨fun h=>hj (h ▸ hk),hk⟩,And.right⟩) i
  simpa only [decide_eq_false (Ne.symm hj)] using h

theorem signs_join (l : Fin m → LiteralEdgeReport d) (r : Fin n → LiteralEdgeReport d) :
    JoinedSigns m n (fun k => ((joinSignedWords ⟨m,l⟩ ⟨n,r⟩).2 k).1) := by
  constructor <;> intro i <;> simp [joinSignedWords, Fin.addCases_right]

theorem cast_strict (n : ℕ) : StrictMono (Fin.castAdd n : Fin m → Fin (m+n)) := by
  intro i j h; exact h

theorem nat_strict (m : ℕ) : StrictMono (Fin.natAdd m : Fin n → Fin (m+n)) := by
  intro i j h; exact Nat.add_lt_add_left h m

#print axioms backTag_dropped
#print axioms backTag_opposite
end Response.SATModel.ReverseReport

module

public import SATEnergyActiveCoverage
@[expose] public section

/-! The arbitrary owner walk used in a formula's neighbourhood is witnessed
by a no-longer port walk with no immediate reversal. Bound the latter directly
by the already verified active queue coverage. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.SocketQueue

variable {S V : Type} (owner : S → V) (ports : V → List S) (mate : S → S)

inductive OwnerWalk : V → List S → V → Prop
  | nil (v) : OwnerWalk v [] v
  | cons (x : S) {tail : List S} {dst : V} :
      OwnerWalk (owner (mate x)) tail dst → OwnerWalk (owner x) (x::tail) dst

theorem OwnerWalk.inv_cons {v w : V} {tr : List S}
    (h : OwnerWalk owner mate v tr w) (x : S) (tail : List S) (he : tr=x::tail) :
    owner x=v ∧ OwnerWalk owner mate (owner (mate x)) tail w := by
  cases h with
  | nil v => cases he
  | cons y h =>
    cases he
    exact ⟨rfl,h⟩

def NoImmediateReturn : List S → Prop
  | [] => True
  | [_] => True
  | x::y::tr => y≠mate x ∧ NoImmediateReturn (y::tr)

theorem OwnerWalk.compress {v w : V} {tr : List S}
    (h : OwnerWalk owner mate v tr w) (inv : Function.Involutive mate) :
    ∃ tr', OwnerWalk owner mate v tr' w ∧ NoImmediateReturn mate tr' ∧ tr'.length≤tr.length := by
  induction h with
  | nil v => exact ⟨[],.nil v,trivial,le_rfl⟩
  | @cons x tail dst h ih =>
    obtain ⟨tr',hw,hn,hl⟩ := ih
    cases tr' with
    | nil => exact ⟨[x],.cons x hw,trivial,by simp⟩
    | cons y tr' =>
      change tr'.length+1≤tail.length at hl
      by_cases hrev : y=mate x
      · subst y
        have hw' := (hw.inv_cons owner mate _ _ rfl).2
        rw [inv x] at hw'
        have ht : NoImmediateReturn mate tr' := by
          cases tr' with
          | nil => trivial
          | cons a zz => exact hn.2
        exact ⟨tr',hw',ht,by simp only [List.length_cons]; omega⟩
      · exact ⟨x::y::tr',.cons x hw,⟨hrev,hn⟩,by simp only [List.length_cons]; omega⟩

theorem ownerWalk_edges_of_covered (hPorts : ∀ s,s∈ports (owner s))
    {v w : V} {x : S} {tail : List S}
    (h : OwnerWalk owner mate v (x::tail) w) (hn : NoImmediateReturn mate (x::tail))
    (tr : List (S×S)) (d : ℕ) (hl : tail.length≤d)
    (hc : portCovered owner ports mate tr d x) :
    ∀ y∈x::tail,(y,mate y)∈tr := by
  induction d generalizing v w x tail with
  | zero =>
    have he : tail=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst tail
    intro y hy
    have hy' := List.mem_singleton.mp hy
    change (x,mate x)∈tr at hc
    simpa only [hy'] using hc
  | succ d ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hc.1
    · cases tail with
      | nil => cases hy
      | cons z tail =>
        have hh := (h.inv_cons owner mate x (z::tail) rfl).2
        have ho := (hh.inv_cons owner mate z tail rfl).1
        apply ih (v:=owner z) (w:=w) (x:=z) (tail:=tail)
        · exact ho.symm ▸ hh
        · exact hn.2
        · simpa only [List.length_cons,Nat.succ_le_succ_iff] using hl
        · apply hc.2 z
          · rw [← ho]
            exact hPorts z
          · exact hn.1
        · exact hy

#print axioms OwnerWalk.compress
#print axioms ownerWalk_edges_of_covered
end Response.SATModel.EnergyBridge.SocketQueue

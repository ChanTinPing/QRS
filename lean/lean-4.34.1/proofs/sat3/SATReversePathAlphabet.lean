module

public import SATReversePathCoding
@[expose] public section

/-! Physical rank, after removal of the entering position, amongst
the slots of the same arm. Clause sockets are a single arm. Thus all
addresses use only the observable signs and positions. -/
noncomputable section
open scoped Classical
open Finset
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

abbrev RouteDigit := Bool × ℕ

def portBefore {n : ℕ} (arm : Fin n→Bool) (i j : Fin n) :=
  univ.filter (fun k=>k ≠ i ∧ arm k=arm j ∧ k<j)

def portCode {n : ℕ} (arm : Fin n→Bool) (i j : Fin n) : RouteDigit :=
  (arm j,(portBefore arm i j).card)

theorem portBefore_lt {n : ℕ} {arm : Fin n→Bool} {i j k : Fin n}
    (hj : j ≠ i) (h : arm j=arm k) (hjk : j<k) :
    (portBefore arm i j).card<(portBefore arm i k).card := by
  apply card_lt_card
  constructor
  · intro a ha
    obtain ⟨hu,hai,haj,hl⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hu,hai,haj.trans h,hl.trans hjk⟩
  · intro hs
    have hjj := hs (mem_filter.mpr ⟨mem_univ _,hj,h,hjk⟩)
    exact lt_irrefl j (mem_filter.mp hjj).2.2.2

theorem portCode_unique {n : ℕ} (arm : Fin n→Bool) (i : Fin n) :
    Function.Injective (fun j : {j : Fin n // j≠i}=>portCode arm i j.val) := by
  intro j k he
  have ht := congrArg Prod.fst he
  have hp := congrArg Prod.snd he
  rcases lt_trichotomy j.val k.val with h|h|h
  · exact False.elim ((portBefore_lt (arm:=arm) j.property ht h).ne hp)
  · exact Subtype.ext h
  · exact False.elim ((portBefore_lt (arm:=arm) k.property ht.symm h).ne hp.symm)

def reverseAddr {J : Type} (sign : J→Bool) : ExitCode J RouteDigit where
  atTurn u := portCode
    (fun i=>if u.side then false else decide (sign (u.word.2 i)=sign (u.word.2 u.entry)))
    u.entry u.exit
  unique side q := portCode_unique
    (fun i=>if side then false else decide (sign (q.val.1.2 i)=sign (q.val.1.2 q.val.2))) q.val.2

#print axioms portCode_unique
end Response.SATModel.ReverseReport

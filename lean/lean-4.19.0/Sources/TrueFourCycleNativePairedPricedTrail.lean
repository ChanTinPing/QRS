module

public import TrueFourCycleNativePairedActualPositive
public import TrueFourCycleNativeEffectiveMarkedAncestry
@[expose] public section

/-! Canonical physical trace of a genuinely alternating pivotal path.
Each nonfinal enrollment carries an actual full-fuel positive square
cavity at the recorded local gate. The last action is merely a read:
a pivot is not counted as a positive ordinary enrollment. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
variable {O C T V : Type*} [LinearOrder V]

def pivotalActions (next : O→C) (c : C) : List O → List (Action C O)
  | [] => []
  | [o] => [.read c o]
  | o::v::os => .read c o :: .invoke c o :: pivotalActions next (next o) (v::os)

def pivotalPaidSteps (next : O→C) (c : C) (left right : O→V) (s : V) :
    List O → List (C×O×V×V)
  | [] => []
  | [_] => []
  | o::v::os => (c,o,s,right o) :: pivotalPaidSteps next (next o) right left (right o) (v::os)

def pivotalLast (next : O→C) (c : C) (left right : O→V) (s : V) :
    List O → Option (C×O×V×V)
  | [] => none
  | [o] => some (c,o,s,right o)
  | o::v::os => pivotalLast next (next o) right left (right o) (v::os)

theorem paired_pivotal_trace_has_actual_prices
    {g : Graph} {os : List Offer}
    (P : Presentation O C g os)
    (cat : C→List O) (hCat : ∀ c,cat c⊆P.catalog c)
    (kind : O→T) (p : T) (depth fuel : ℕ) (hf : depth≤fuel)
    (l r : O→V) (s : V) (c : C) (L : List O)
    (hL : ¬RawReach l cat P.next depth c s) (hR : ¬RawReach r cat P.next depth c s)
    (hPair : PairedPivotPath (cat∘P.next) kind p depth l r s (cat c) L) :
    ∃ d a u v, pivotalLast P.next c l r s L=some (d,a,u,v) ∧ kind a=p ∧ v<u ∧
      CatalogReadAncestry P c d a (pivotalActions P.next c L) ∧
      (pivotalActions P.next c L).length≤2*depth+1 ∧
      (∀ m∈pivotalPaidSteps P.next c l r s L,
        Action.invoke m.1 m.2.1∈pivotalActions P.next c L ∧
        kind m.2.1≠p ∧ m.2.2.2<m.2.2.1 ∧
        l m.2.1=r m.2.1 ∧ m.2.2.2=l m.2.1 ∧
        ((timed l cat P.next fuel (P.next m.2.1) (l m.2.1)).2=true ∧
         (timed r cat P.next fuel (P.next m.2.1) (r m.2.1)).2=false ∨
         (timed l cat P.next fuel (P.next m.2.1) (l m.2.1)).2=false ∧
         (timed r cat P.next fuel (P.next m.2.1) (r m.2.1)).2=true)) := by
  induction depth generalizing l r s c L with
  | zero => exact hPair.elim
  | succ k ih =>
    cases L with
    | nil => exact hPair.elim
    | cons o L =>
      have hWhole := hPair
      obtain ⟨ho,ht,_,_,_,_,hTail⟩ := hPair
      rcases hTail with ⟨hp,rfl⟩|⟨hp,hSame,_,hDesc⟩
      · refine ⟨c,o,s,r o,rfl,hp,ht,.atRoot (hCat c ho),by simp [pivotalActions],?_⟩
        simp [pivotalPaidSteps]
      · cases L with
        | nil =>
          cases k <;> exact hDesc.elim
        | cons x xs =>
          have hLeftChild : ¬RawReach l cat P.next k (P.next o) (l o) :=
            fun h=>hL ⟨o,ho,hSame.trans_lt ht,h⟩
          have hRightChild : ¬RawReach r cat P.next k (P.next o) (r o) :=
            fun h=>hR ⟨o,ho,ht,h⟩
          obtain ⟨d,a,u,v,hLast,ha,hu,hA,hLen,hPaid⟩ := ih (Nat.le_of_succ_le hf) r l
            (r o) (P.next o) (x::xs) hRightChild (hSame ▸ hLeftChild) hDesc
          refine ⟨d,a,u,v,hLast,ha,hu,.child (hCat c ho) hA,?_,?_⟩
          · simp only [pivotalActions,List.length_cons]
            omega
          · intro m hm
            simp only [pivotalPaidSteps,List.mem_cons] at hm
            rcases hm with rfl|hm
            · have h := paired_path_ordinary_mark_positive_at_common_fuel cat P.next kind p
                (k+1) fuel hf l r s c (o::x::xs) hL hR
                hWhole
                  o (by simp) hp
              exact ⟨by simp [pivotalActions],hp,ht,hSame,hSame.symm,h.2⟩
            · have h := hPaid m hm
              exact ⟨by simp [pivotalActions,h.1],h.2.1,h.2.2.1,h.2.2.2.1.symm,
                h.2.2.2.2.1.trans h.2.2.2.1,
                h.2.2.2.2.2.elim (fun h=>.inr ⟨h.2,h.1⟩) (fun h=>.inl ⟨h.2,h.1⟩)⟩

end
end JSP960.TrueFourCycle


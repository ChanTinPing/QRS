module

public import SATReverseVariableRank
@[expose] public section

noncomputable section
open scoped Classical
open MeasureTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {v : List RouteDigit}

def OutAgrees (v : List RouteDigit) (x y : LiteralEdgeReport d) : Prop :=
  ∀ s : Bool, Agrees d true v (s,x) (s,y)

theorem variable_join_lift (s : Bool) (i : Fin (m+1)) (l l' : Fin n → LiteralEdgeReport d)
    (r r' : Fin (m+1) → LiteralEdgeReport d)
    (ho : ∀ j, OutAgrees ((false,i.val)::v) (l j) (l' j))
    (hs : ∀ (j : Fin (m+1)) (k : Fin m), i=j.succAbove k → OutAgrees ((true,k.val)::v) (r j) (r' j)) :
    let a := fun x y => (⟨joinSignedWords (Y:=LiteralEdgeReport d) ⟨n,x⟩ ⟨m+1,y⟩,
      Fin.natAdd n i⟩ : AtWordPort _)
    let b := fun x y => (⟨joinSignedWords (Y:=LiteralEdgeReport d) ⟨m+1,y⟩ ⟨n,x⟩,
      Fin.castAdd n i⟩ : AtWordPort _)
    WordAgrees d false v (if s then a l r else b l r)
      (if s then a l' r' else b l' r') := by
  intro a b
  cases s
  · have H := signs_join r l
    refine WordAgrees.atEntry (Fin.castAdd n i) ?_ ?_
    · intro j; refine Fin.addCases ?_ ?_ j <;> intro k <;> simp [Fin.addCases_right]
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro t ht
        obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (show i≠t from
          fun h=>ht (congrArg (Fin.castAdd n) h.symm))
        erw [show i=t.succAbove k from hk.symm,backTag_dropped _ false _ (cast_strict n) H.left]
        simp only [Fin.addCases_left]
        exact hs t k hk.symm false
      · intro t _
        erw [backTag_opposite _ false _ (cast_strict n) H.left i (Fin.natAdd (m+1) t) (by simp [joinSignedWords,Fin.addCases_right])]
        simp only [Fin.addCases_right]
        exact ho t true
  · have H := signs_join l r
    refine WordAgrees.atEntry (Fin.natAdd n i) ?_ ?_
    · intro j; refine Fin.addCases ?_ ?_ j <;> intro k <;> simp [Fin.addCases_right]
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro t _
        erw [backTag_opposite _ true _ (nat_strict n) H.right i (Fin.castAdd (m+1) t) (by simp [joinSignedWords])]
        simp only [Fin.addCases_left]
        exact ho t false
      · intro t ht
        obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (show i≠t from
          fun h=>ht (congrArg (Fin.natAdd n) h.symm))
        erw [show i=t.succAbove k from hk.symm,backTag_dropped _ true _ (nat_strict n) H.right]
        simp only [Fin.addCases_right]
        exact hs t k hk.symm true

#print axioms variable_join_lift
end Response.SATModel.ReverseReport

module

public import SATReverseMaskBlind
public import SATReverseMenuSchedule
@[expose] public section

/-! A physical ancestral censor can be described without finding the
node it deletes. Compare the labels at all *other* addresses. This
version makes sense even when an invalid address is requested. -/
noncomputable section
open scoped Classical
open MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def stripLabels (k : ℕ) : (d : ℕ) → (x : BareShape (k+d)) →
    ShapeLeaves d (stripShape k d x) → BareShape k
  | 0,x,_ => x
  | d+1,x,⟨⟨false,i,false⟩,j⟩ => stripLabels k d (x.1.2 i).1 j
  | d+1,x,⟨⟨false,i,true⟩,j⟩ => stripLabels k d (x.1.2 i).2 j
  | d+1,x,⟨⟨true,i,false⟩,j⟩ => stripLabels k d (x.2.2 i).1 j
  | d+1,x,⟨⟨true,i,true⟩,j⟩ => stripLabels k d (x.2.2 i).2 j

theorem strip_rebuild (k d : ℕ) (x : BareShape (k+d)) :
    cutBareShape k d (stripShape k d x) (stripLabels k d x)=x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨⟨m,s⟩,⟨n,t⟩⟩ := x
    rw [cutBareShape]
    apply Prod.ext
    · refine congrArg (Sigma.mk (β:=fun l=>Fin l→ShapesAt (k+d)) m) ?_
      funext i
      exact Prod.ext (ih (s i).1) (ih (s i).2)
    · refine congrArg (Sigma.mk (β:=fun l=>Fin l→ShapesAt (k+d)) n) ?_
      funext i
      exact Prod.ext (ih (t i).1) (ih (t i).2)

def evenMasked (k d : ℕ) (v : List RouteDigit) (x y : BareShape (k+d)) : Prop :=
  ∃ (s : BareShape d) (u w : ShapeLeaves d s → BareShape k),
    x=cutBareShape k d s u ∧ y=cutBareShape k d s w ∧
    ∀ j,evenAddress d s j ≠ v → u j=w j

def oddMasked (k d : ℕ) (v : List RouteDigit) (x y : BareShape (k+(d+1))) : Prop :=
  ∃ (s : BareShape (d+1)) (u w : ShapeLeaves (d+1) s → BareShape k),
    x=cutBareShape k (d+1) s u ∧ y=cutBareShape k (d+1) s w ∧
    ∀ j,oddAddress d s ((oddLeafPair d s).symm j).1 ≠ v → u j=w j

theorem evenMasked_unchanged (k d : ℕ) (v : List RouteDigit) (x : BareShape (k+d)) :
    evenMasked k d v x x :=
  ⟨_,_,_,(strip_rebuild k d x).symm,(strip_rebuild k d x).symm,fun _ _=>rfl⟩

theorem oddMasked_unchanged (k d : ℕ) (v : List RouteDigit) (x : BareShape (k+(d+1))) :
    oddMasked k d v x x :=
  ⟨_,_,_,(strip_rebuild k (d+1) x).symm,(strip_rebuild k (d+1) x).symm,fun _ _=>rfl⟩

#print axioms strip_rebuild
end Response.SATModel.ReverseReport

module

public import Response.Cube.Unpack
public import Response.Cube.SignalsStep
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal.Clock.Bundle
variable {X Y A : Space} {d n : ℕ} {K W : Finset (Edge d)} {a : Layout X Y K}

abbrev Slot (X A : Space) := X.Ω → (iid 3 (timed A)).Ω

def asTriple (A : Space) (q : Slot X A) : Bundle X := ⟨iid 3 (timed A),q⟩

def children (A : Space) (q : Slot X A) : List (Bundle X) :=
  List.ofFn fun i : Fin 3 => ⟨A,fun z => (q z i).2⟩

theorem release (A : Space) (q : Slot X A) (f : W ≃ Fin 3) (l : List (Bundle X))
    (h : Available a (pack (asTriple A q :: l))) :
    ∃ (R : Space) (u : Unread a W R),
      (∀ z i, u.read (a.other z) i = (q z (f i)).1) ∧
      (∀ t, Available (u.fail t) (pack (children A q ++ l))) ∧
      ∀ g : Disjoint K W, Available (u.grow g) (pack (children A q ++ l)) := by
  obtain ⟨Z,p,eq⟩ := h
  let s := p.collect (A:=A) (R:=(pack l).target) f
  refine ⟨_,s.clocksFrom,?_,?_,?_⟩
  · intro z i
    change ((p.take (a.other z)).1 (f i)).1 = _
    rw [eq]
    rfl
  · intro t
    have v : Available (s.clocksFrom.fail t)
        (join ⟨iid 3 A,fun z i => (q z i).2⟩ (pack l)) := by
      refine ⟨_,s.onFailure t,?_⟩
      intro z
      change ((fun i => ((p.take (a.other z)).1 i).2),(p.take (a.other z)).2) = _
      rw [eq]
      rfl
    exact v.change (Gives.split (Gives.unpack A (fun z i => (q z i).2)))
  · intro g
    have v : Available (s.clocksFrom.grow g)
        (join ⟨iid 3 A,fun z i => (q z i).2⟩ (pack l)) := by
      refine ⟨_,s.onSuccess g,?_⟩
      intro z
      change ((fun i => ((p.take (a.other z)).1 i).2),(p.take (a.other z)).2) = _
      rw [eq]
      rfl
    exact v.change (Gives.split (Gives.unpack A (fun z i => (q z i).2)))

end Response.Cube.Ideal.Clock.Bundle

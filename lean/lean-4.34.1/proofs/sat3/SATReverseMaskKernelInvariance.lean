module

public import SATReverseAddressFibre
@[expose] public section

noncomputable section
open scoped Classical
open MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem evenMasked_kernel {k d : ℕ} {v : List RouteDigit} {x y : BareShape (k+d)}
    (h : evenMasked k d v x y) :
    ((menuAt (k+d) (2*d)).2.read x v).law=((menuAt (k+d) (2*d)).2.read y v).law := by
  rw [menuAt_even,evenLevel_of_add]
  obtain ⟨s,u,w,rfl,rfl,he⟩ := h
  by_cases hi : ∃ i, evenAddress d s i=v
  · obtain ⟨i,rfl⟩:=hi
    exact evenMenu_blind k d s i u w (fun j hj=>he j (fun h'=>hj (evenAddress_injective d s h')))
  · have hw : u=w := funext fun j=>he j (fun h'=>hi ⟨j,h'⟩)
    subst w
    rfl

theorem oddMasked_kernel {k d : ℕ} {v : List RouteDigit} {x y : BareShape (k+(d+1))}
    (h : oddMasked k d v x y) :
    ((menuAt (k+(d+1)) (2*d+1)).2.read x v).law=
      ((menuAt (k+(d+1)) (2*d+1)).2.read y v).law := by
  rw [menuAt_odd,oddLevel_of_add]
  obtain ⟨s,u,w,rfl,rfl,he⟩ := h
  by_cases hi : ∃ i, oddAddress d s i=v
  · obtain ⟨i,rfl⟩:=hi
    apply oddMenu_blind k d s i u w
    intro j hL hR
    apply he j
    intro hj
    have hs := oddAddress_injective d s hj
    have hp := (oddLeafPair d s).apply_symm_apply j
    generalize (oddLeafPair d s).symm j=p at hp hs
    obtain ⟨a,b⟩:=p
    change a=i at hs
    subst a
    cases b
    · exact hL hp.symm
    · exact hR hp.symm
  · have hw : u=w := funext fun j=>he j (fun h'=>hi ⟨_,h'⟩)
    subst w
    rfl

#print axioms evenMasked_kernel
#print axioms oddMasked_kernel
end Response.SATModel.ReverseReport

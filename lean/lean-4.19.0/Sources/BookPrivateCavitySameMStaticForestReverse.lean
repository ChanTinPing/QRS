module

public import BookPrivateCavitySameMStaticMarkedForestMass
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM

variable {V : Type*}

theorem hostWalk_getLastD_is_last (N : V→Finset V) {k : ℕ} {x : V} {w : List V}
    (h : IsHostWalkFrom N k x w) (z : V) : w.getLast?=some (w.getLastD z) := by
  induction h generalizing z with
  | zero => rfl
  | @next k x y w _ hw ih =>
    rw [List.getLastD_cons]
    obtain ⟨a,l,rfl⟩ : ∃ a l,w=a::l := by cases hw <;> exact ⟨_,_,rfl⟩
    simpa only [List.getLast?_cons_cons] using ih x

theorem hostWalk_reverse_to_start (N : V→Finset V) (hSym : ∀ x y,y∈N x→x∈N y)
    {k : ℕ} {x : V} {w : List V} (h : IsHostWalkFrom N k x w) (z : V) :
    IsHostWalkFrom N k (w.getLastD z) w.reverse := by
  induction h generalizing z with
  | zero => exact .zero _
  | @next k x y w hxy hw ih =>
    rw [List.reverse_cons,List.getLastD_cons]
    apply hostWalk_oneMore N (ih x)
    · rw [List.getLast?_reverse]
      have he := hostWalk_first N k y w hw x
      cases hw <;> rfl
    · exact hSym x y hxy

end JSP960.BookPrivateCavity.SameM

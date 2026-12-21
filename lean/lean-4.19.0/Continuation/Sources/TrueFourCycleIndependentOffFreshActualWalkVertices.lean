module

public import TrueFourCycleIndependentOffFreshOriginalMaskPayments
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators Matrix
noncomputable section

/-- The literal sequence of m+1 endpoint labels of a length-m
tape includes the start at index 0. -/
def offFreshWalkVertex {I : Type*} :
    (m : ℕ) → I → OffFreshWalkCode I m → Fin (m+1) → I
  | 0,x,_,_ => x
  | m+1,x,w,i => Fin.cases x (fun j=>offFreshWalkVertex m w.1 w.2 j) i

theorem off_fresh_walk_vertex_after_cut {I : Type*} (t s : ℕ) :
    ∀ (x : I) (w : OffFreshWalkCode I (s+t)) (j : Fin (s+1)),
      offFreshWalkVertex (s+t) x w ⟨t+j.1,by omega⟩ =
        offFreshWalkVertex s
          (offFreshWalkTapeLast t x (offFreshTakeWalkCode t s w))
          (offFreshDropWalkCode t s w) j := by
  induction t with
  | zero =>
    intro x w j
    simp [offFreshWalkTapeLast,offFreshTakeWalkCode,offFreshDropWalkCode]
  | succ t ih =>
    intro x w j
    have hIndex : (⟨t+1+j.1,by omega⟩ : Fin (s+(t+1)+1)) =
        (⟨t+j.1,by omega⟩ : Fin (s+t+1)).succ := Fin.ext (by simp; omega)
    rw [hIndex]
    change offFreshWalkVertex (s+t) w.1 w.2 ⟨t+j.1,by omega⟩ =
      offFreshWalkVertex s
        (offFreshWalkTapeLast t w.1 (offFreshTakeWalkCode t s w.2))
        (offFreshDropWalkCode t s w.2) j
    exact ih w.1 w.2 j

theorem off_fresh_walk_vertex_at_cut {I : Type*} (t s : ℕ)
    (x : I) (w : OffFreshWalkCode I (s+t)) :
    offFreshWalkVertex (s+t) x w ⟨t,by omega⟩ =
      offFreshWalkTapeLast t x (offFreshTakeWalkCode t s w) := by
  have hh := off_fresh_walk_vertex_after_cut t s x w 0
  have h0 : ∀ (m : ℕ) (y : I) (v : OffFreshWalkCode I m),offFreshWalkVertex m y v 0=y := by
    intro m y v
    cases m <;> rfl
  simpa [h0] using hh

/-- The exact repeat predicate compares the same two actual tape
vertices as the cut-product mask, not two re-drawn coordinates. -/
theorem off_fresh_walk_repeat_iff_native_vertices {I : Type*} (a d b : ℕ)
    (x : I) (w : OffFreshWalkCode I (b+d+a)) :
    let Z := offFreshWalkTapeLast a x (offFreshTakeWalkCode a (b+d) w)
    let Mid := offFreshTakeWalkCode d b (offFreshDropWalkCode a (b+d) w)
    offFreshWalkTapeLast d Z Mid=Z ↔
      offFreshWalkVertex (b+d+a) x w ⟨a+d,by omega⟩ =
        offFreshWalkVertex (b+d+a) x w ⟨a,by omega⟩ := by
  intro Z Mid
  rw [off_fresh_walk_vertex_at_cut a (b+d) x w]
  have hLeft := off_fresh_walk_vertex_after_cut a (b+d) x w (⟨d,by omega⟩ : Fin (b+d+1))
  rw [hLeft,off_fresh_walk_vertex_at_cut d b]

#print axioms off_fresh_walk_vertex_at_cut
#print axioms off_fresh_walk_repeat_iff_native_vertices
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

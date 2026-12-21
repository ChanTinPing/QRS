module

public import BookPrivateCavitySameMStaticPathBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

inductive IsHostWalkFrom (N : V→Finset V) : ℕ → V → List V → Prop where
  | zero (x : V) : IsHostWalkFrom N 0 x [x]
  | next {k : ℕ} {x y : V} {w : List V} (h : y∈N x) (hw : IsHostWalkFrom N k y w) :
      IsHostWalkFrom N (k+1) x (x::w)

theorem fixedStartHostWalk_spec (N : V→Finset V) (k : ℕ) (x : V) (w : List V) :
    w∈fixedStartHostWalk N k x ↔ IsHostWalkFrom N k x w := by
  induction k generalizing x w with
  | zero =>
      constructor
      · intro h
        simp [fixedStartHostWalk] at h
        subst w
        exact .zero x
      · intro h
        cases h
        simp [fixedStartHostWalk]
  | succ k ih =>
      constructor
      · intro h
        obtain ⟨y,hy,h'⟩ := Finset.mem_biUnion.mp h
        obtain ⟨tail,ht,rfl⟩ := Finset.mem_image.mp h'
        exact .next hy ((ih y tail).mp ht)
      · intro h
        cases h with
        | next hy ht =>
            exact Finset.mem_biUnion.mpr ⟨_,hy,Finset.mem_image.mpr ⟨_,(ih _ _).mpr ht,rfl⟩⟩

omit [DecidableEq V] in
theorem hostWalk_length (N : V→Finset V) {k : ℕ} {x : V} {w : List V}
    (h : IsHostWalkFrom N k x w) : w.length=k+1 := by
  induction h with
  | zero => rfl
  | next _ _ ih => simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using congrArg Nat.succ ih

def alternatingOrientations : Bool → ℕ → List Bool
  | s,0 => [s]
  | s,k+1 => s::alternatingOrientations (!s) k

inductive IsAlternating : List Bool→ Prop where
  | one (s : Bool) : IsAlternating [s]
  | step (s : Bool) (t : List Bool) (ht : IsAlternating ((!s)::t)) : IsAlternating (s::(!s)::t)

theorem alternatingOrientations_length (b : Bool) (k : ℕ) :
    (alternatingOrientations b k).length=k+1 := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => simp [alternatingOrientations,ih,Nat.add_assoc]

theorem alternatingOrientations_complete (l : List Bool) (h : IsAlternating l) :
    ∃ s : Bool, ∃ k : ℕ,l=alternatingOrientations s k := by
  induction h with
  | one s => exact ⟨s,0,rfl⟩
  | step s t ht ih =>
      obtain ⟨b,k,hb⟩ := ih
      have hhead : b= !s := by
        cases k <;> simp [alternatingOrientations] at hb ⊢
        · have hh := hb.1
          cases b <;> cases s <;> simp at hh ⊢
        · have hh := hb.1
          cases b <;> cases s <;> simp at hh ⊢
      exact ⟨s,k+1,by simp [alternatingOrientations,←hhead,←hb]⟩

variable [Fintype V]

theorem rootedColoredPath_spec (N : V→Finset V) (k : ℕ) (w : List V) (b : Bool) :
    (w,b)∈rootedColoredPath N k ↔ (∃ x,IsHostWalkFrom N k x w) ∧ w.Nodup := by
  unfold rootedColoredPath allHostWalk
  simp [Finset.mem_product,Finset.mem_biUnion,fixedStartHostWalk_spec]

end JSP960.BookPrivateCavity.SameM

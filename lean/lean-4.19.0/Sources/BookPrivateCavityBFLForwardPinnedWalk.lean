module

public import BookPrivateCavityWalkExposure
public import BookPrivateCavityBFLForwardSideLink
@[expose] public section

namespace JSP960.BookPrivateCavity
section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (adj : V → V → Prop) [DecidableRel adj]

/-- The precise fiber when one intermediate label of a walk is pinned.
No independence and no artificial multiplicity factor are used. -/
abbrev walkPinnedAt (l r : ℕ) (u x v : V) :=
  {w : WalkTuple adj (l+r) u v // w.1 ⟨l,by omega⟩ = x}

noncomputable def splitPinnedWalk (l r : ℕ) (u x v : V) :
    walkPinnedAt adj l r u x v → WalkTuple adj l u x × WalkTuple adj r x v := fun w =>
  ⟨⟨fun i => w.1.1 ⟨i.1,by have := i.2; omega⟩,w.1.2.1,
    (fun i => w.1.2.2.1 ⟨i.1,by have := i.2; omega⟩),w.2⟩,
   ⟨fun i => w.1.1 ⟨l+i.1,by have := i.2; omega⟩,w.2,
    (fun i => w.1.2.2.1 ⟨l+i.1,by have := i.2; omega⟩),w.1.2.2.2⟩⟩

omit [Fintype V] [DecidableEq V] [DecidableRel adj] in
theorem splitPinnedWalk_injective (l r : ℕ) (u x v : V) :
    Function.Injective (splitPinnedWalk adj l r u x v) := by
  intro w w' h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  have h₁ := congrArg (fun t : WalkTuple adj l u x × WalkTuple adj r x v => t.1.1) h
  have h₂ := congrArg (fun t : WalkTuple adj l u x × WalkTuple adj r x v => t.2.1) h
  by_cases hi : i.val ≤ l
  · exact congrFun h₁ ⟨i.1,by omega⟩
  · have h' := congrFun h₂ (⟨i.1-l,by have := i.2; omega⟩ : Fin (r+1))
    change w.1.1 ⟨l+(i.1-l),_⟩ = w'.1.1 ⟨l+(i.1-l),_⟩ at h'
    have he : (⟨l+(i.1-l),by have := i.2; omega⟩ : Fin (l+r+1)) = i := Fin.ext (by
      change l+(i.1-l)=i.1; omega)
    rwa [he] at h'


noncomputable def joinPinnedWalk (l r : ℕ) (u x v : V)
    (fg : WalkTuple adj l u x × WalkTuple adj r x v) :
    walkPinnedAt adj l r u x v := by
  let f := fg.1
  let g := fg.2
  let m (i : Fin (l+r+1)) := if h : i.val≤l then f.1 ⟨i.val,by omega⟩
    else g.1 ⟨i.val-l,by have := i.2; omega⟩
  have hLeft (i : Fin (l+1)) : m ⟨i.val,by have := i.2; omega⟩ = f.1 i := by
    simp only [m]
    rw [dite_eq_left (by have := i.2; omega)]
  have hRight (i : Fin (r+1)) : m ⟨l+i.val,by have := i.2; omega⟩ = g.1 i := by
    by_cases h : i.val=0
    · obtain rfl : i = 0 := Fin.ext h
      rw [show (⟨l+(0:Fin (r+1)).val,_⟩ : Fin (l+r+1)) =
          ⟨(Fin.last l).val,by change l<l+r+1; omega⟩ by apply Fin.ext; simp, hLeft]
      exact f.2.2.2.trans g.2.1.symm
    · simp only [m]
      rw [dite_eq_right (by omega)]
      exact congrArg g.1 (Fin.ext (by simp))
  refine ⟨⟨m,hLeft (0 : Fin (l+1)) |>.trans f.2.1,?_,
    hRight (Fin.last r) |>.trans g.2.2.2⟩,hLeft (Fin.last l) |>.trans f.2.2.2⟩
  intro i
  by_cases hi : i.val<l
  · let j : Fin l := ⟨i.val,hi⟩
    have hh := f.2.2.1 j
    rw [← hLeft j.castSucc,← hLeft j.succ] at hh
    exact hh
  · let j : Fin r := ⟨i.val-l,by have := i.2; omega⟩
    have hh := g.2.2.1 j
    rw [← hRight j.castSucc,← hRight j.succ] at hh
    have h₁ : (⟨l+j.castSucc.val,by have := j.2; omega⟩ : Fin (l+r+1)) = i.castSucc :=
      Fin.ext (by change l+(i.val-l)=i.val; omega)
    have h₂ : (⟨l+j.succ.val,by have := j.2; omega⟩ : Fin (l+r+1)) = i.succ :=
      Fin.ext (by change l+(i.val-l+1)=i.val+1; omega)
    rwa [h₁,h₂] at hh

omit [Fintype V] [DecidableEq V] [DecidableRel adj] in
theorem splitPinnedWalk_surjective (l r : ℕ) (u x v : V) :
    Function.Surjective (splitPinnedWalk adj l r u x v) := by
  intro fg
  refine ⟨joinPinnedWalk adj l r u x v fg,?_⟩
  apply Prod.ext <;> apply Subtype.ext <;> funext i
  · change (if h : i.val ≤ l then fg.1.1 ⟨i.val,by omega⟩ else
      fg.2.1 ⟨i.val-l,by have := i.2; omega⟩) = fg.1.1 i
    rw [dite_eq_left (by have := i.2; omega)]
  · change (if h : l+i.val ≤ l then fg.1.1 ⟨l+i.val,by omega⟩ else
      fg.2.1 ⟨l+i.val-l,by have := i.2; omega⟩) = fg.2.1 i
    by_cases hi : i.val=0
    · obtain rfl : i = 0 := Fin.ext hi
      rw [dite_eq_left (by simp)]
      exact fg.1.2.2.2.trans fg.2.2.1.symm
    · rw [dite_eq_right (by omega)]
      exact congrArg fg.2.1 (Fin.ext (by simp))

theorem pinned_walk_card_exact (l r : ℕ) (u x v : V) :
    Fintype.card (walkPinnedAt adj l r u x v) =
      Fintype.card (WalkTuple adj l u x) * Fintype.card (WalkTuple adj r x v) := by
  classical
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (Equiv.ofBijective _ ⟨splitPinnedWalk_injective adj l r u x v,
    splitPinnedWalk_surjective adj l r u x v⟩)

theorem pinned_walk_card (l r : ℕ) (u x v : V) :
    Fintype.card (walkPinnedAt adj l r u x v) ≤
      Fintype.card (WalkTuple adj l u x) * Fintype.card (WalkTuple adj r x v) := by
  classical
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective
    (splitPinnedWalk adj l r u x v) (splitPinnedWalk_injective adj l r u x v)


/-- Dropping disjointness between the two path segments gives the
usable upper bound for a pinned simple side-core path. -/
theorem pinned_simple_walk_card (l r : ℕ) (u x v : V) :
    Fintype.card {w : walkPinnedAt adj l r u x v // Function.Injective w.1.1} ≤
      Fintype.card (WalkTuple adj l u x) * Fintype.card (WalkTuple adj r x v) :=
  (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
    (pinned_walk_card adj l r u x v)

end
end JSP960.BookPrivateCavity


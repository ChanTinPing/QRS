module

public import Response.Cube.Bundle
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal.Clock.Bundle
variable {X Y A : Space} {d : ℕ} {K W : Finset (Edge d)}

theorem Gives.unpack {m : ℕ} (A : Space) (x : X.Ω → (iid m A).Ω) :
    Gives ⟨iid m A,x⟩ (pack (List.ofFn fun i : Fin m => ⟨A,fun z => x z i⟩)) := by
  induction m with
  | zero =>
    simp only [List.ofFn_zero,pack]
    exact (insertEmpty _).trans (dropLeft _ _)
  | succ m ih =>
    rw [List.ofFn_succ,pack]
    let p : Bundle X := ⟨A,fun z => x z 0⟩
    let r : Bundle X := ⟨iid m A,fun z i => x z i.succ⟩
    have h : Gives ⟨iid (m+1) A,x⟩ (join p r) := by
      refine ⟨_,pick A 0,?_⟩
      intro z
      apply Prod.ext rfl
      funext i
      exact congrArg (x z) (Fin.zero_succAbove i)
    exact h.trans (right p (ih _))

theorem Gives.drop (l m : List (Bundle X)) : Gives (pack (l ++ m)) (pack l) := by
  induction l with
  | nil => exact (insertEmpty _).trans (dropLeft _ _)
  | cons x l ih => exact right x ih

theorem Gives.split {p : Bundle X} {l m : List (Bundle X)} (h : Gives p (pack l)) :
    Gives (pack (p :: m)) (pack (l ++ m)) :=
  (h.left (pack m)).trans (append l m)

theorem Gives.move (l m : List (Bundle X)) (p : Bundle X) :
    Gives (pack (l ++ p :: m)) (pack (p :: (l ++ m))) := by
  apply perm
  induction l with
  | nil => exact List.Perm.refl _
  | cons x l ih => exact (List.Perm.cons x ih).trans (List.Perm.swap _ _ _)

theorem Gives.trim {l m : List (Bundle X)} (sub : l.Sublist m) : Gives (pack m) (pack l) := by
  induction sub with
  | slnil => exact refl _
  | cons a _ ih => exact (dropLeft a _).trans ih
  | cons_cons a _ ih => exact right a ih

theorem Gives.reduce {l m : List (Bundle X)} (sub : l.Subperm m) : Gives (pack m) (pack l) := by
  obtain ⟨_,h,e⟩ := List.subperm_iff.mp sub
  exact (perm h.symm).trans (trim e)

end Response.Cube.Ideal.Clock.Bundle

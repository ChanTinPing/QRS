module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkRepeatTapeEncode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

/-- Literal chronological split with a marked head at zero-based j. -/
theorem off_long_root_split_one_position {I : Type*} (L : List I) (j : ℕ) (y : I)
    (h : L[j]?=some y) :
    L=L.take j++y::(L.drop (j+1)) := by
  induction j generalizing L with
  | zero =>
    cases L with
    | nil => simp at h
    | cons z L =>
      have hz : z=y := by simpa using h
      simp [hz]
  | succ j ih =>
    cases L with
    | nil => simp at h
    | cons z L =>
      have hy : L[j]?=some y := by simpa using h
      simpa [List.take_succ_cons,List.drop_succ_cons] using congrArg (List.cons z) (ih L hy)

theorem off_long_root_split_two_positions {I : Type*}
    (L : List I) (a b : ℕ) (y : I)
    (h₁ : L[a]?=some y) (h₂ : L[a+b+1]?=some y) :
    L=L.take a ++ y::((L.drop (a+1)).take b ++ y::(L.drop (a+b+2))) := by
  have hTail : (L.drop (a+1))[b]?=some y := by
    simpa only [List.getElem?_drop,show a+1+b=a+b+1 by omega] using h₂
  have hInner := off_long_root_split_one_position (L.drop (a+1)) b y hTail
  calc
    L = L.take a ++ y::(L.drop (a+1)) := off_long_root_split_one_position L a y h₁
    _ = L.take a ++ y::((L.drop (a+1)).take b ++ y::((L.drop (a+1)).drop (b+1))) :=
      congrArg (fun Q : List I => L.take a ++ y::Q) hInner
    _ = _ := by rw [List.drop_drop,show a+1+(b+1)=a+b+2 by omega]

/-- The marked coordinates in a closed tape are inside the free
word only when b>0. The collision b=0 is its own signed chart. -/
theorem off_long_root_positive_repeat_tape_slices {I : Type*}
    (j a b c : ℕ) (hj : j=a+b+c+2)
    (t : Fin j→I) (h : t ⟨a,by omega⟩=t ⟨a+b+1,by omega⟩) :
    let L := List.ofFn t
    let y := t ⟨a,by omega⟩
    L=L.take a++y::((L.drop (a+1)).take b++y::L.drop (a+b+2)) ∧
      (L.take a).length=a ∧ ((L.drop (a+1)).take b).length=b ∧
      (L.drop (a+b+2)).length=c := by
  intro L y
  have hL : L.length=j := by simp [L]
  have ha : L[a]?=some y := by simp only [L,y,List.getElem?_ofFn,dite_eq_left (show a<j by omega)]
  have hab : L[a+b+1]?=some y := by
    simpa only [L,y,List.getElem?_ofFn,dite_eq_left (show a+b+1<j by omega)] using congrArg some h.symm
  refine ⟨off_long_root_split_two_positions L a b y ha hab,?_,?_,?_⟩
  · rw [List.length_take,hL]; omega
  · rw [List.length_take,List.length_drop,hL]; omega
  · rw [List.length_drop,hL]; omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

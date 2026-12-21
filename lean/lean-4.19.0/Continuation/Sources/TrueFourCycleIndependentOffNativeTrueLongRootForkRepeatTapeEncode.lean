module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkEndpointRepeatRead
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

def offLongRootEncodeList {I : Type*} (j : ℕ) (L : List I)
    (h : L.length=j) : Fin j→I :=
  fun i => L[i.val]'(by simpa only [h] using i.isLt)

theorem off_long_root_encode_list_exact {I : Type*} (L : List I) :
    ∀ j (h : L.length=j), List.ofFn (offLongRootEncodeList j L h)=L := by
  induction L with
  | nil => intro j h; subst j; rfl
  | cons x L ih =>
    intro j h
    subst j
    change List.ofFn (offLongRootEncodeList (L.length+1) (x::L) rfl)=x::L
    rw [List.ofFn_succ]
    change x::List.ofFn (offLongRootEncodeList L.length L rfl)=x::L
    rw [ih _ rfl]

theorem off_long_root_ofFn_injective {I : Type*} (j : ℕ) :
    Function.Injective (fun f : Fin j→I=>List.ofFn f) := by
  intro f g h
  funext i
  have hh := congrArg (fun L : List I => L[i.val]?) h
  simpa using hh

/-- Reverse map to the original free tape. Two equal marked positions
receive the SAME chosen label; the free blocks are not resampled. -/
theorem off_long_root_repeat_positive_encode {I : Type*}
    (a b c : ℕ) (y : I) (u : Fin a→I) (v : Fin b→I) (w : Fin c→I)
    (j : ℕ) (hj : j=a+b+c+2) :
    ∃! t : Fin j→I,
      List.ofFn t=List.ofFn u++y::(List.ofFn v++y::List.ofFn w) := by
  let L := List.ofFn u++y::(List.ofFn v++y::List.ofFn w)
  have hL : L.length=j := by simp [L]; omega
  refine ⟨offLongRootEncodeList j L hL,off_long_root_encode_list_exact L j hL,?_⟩
  intro t ht
  apply off_long_root_ofFn_injective j
  exact ht.trans (off_long_root_encode_list_exact L j hL).symm

theorem off_long_root_repeat_initial_encode {I : Type*}
    (a b : ℕ) (s : I) (u : Fin a→I) (v : Fin b→I)
    (j : ℕ) (hj : j=a+b+1) :
    ∃! t : Fin j→I,List.ofFn t=List.ofFn u++s::List.ofFn v := by
  let L := List.ofFn u++s::List.ofFn v
  have hL : L.length=j := by simp [L]; omega
  refine ⟨offLongRootEncodeList j L hL,off_long_root_encode_list_exact L j hL,?_⟩
  intro t ht
  apply off_long_root_ofFn_injective j
  exact ht.trans (off_long_root_encode_list_exact L j hL).symm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

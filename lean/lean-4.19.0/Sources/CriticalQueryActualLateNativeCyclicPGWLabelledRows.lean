module

public import CriticalQueryActualLateNativeCyclicPGWFifoCode
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open scoped Classical

/-- Legal complete anonymous tape with deterministic empty-queue padding. -/
def nativePgwClosedWidthTape : ℕ→List (Option ℕ)→Prop
  | width,[]=>width=0
  | width,none::xs=>width=0 ∧ nativePgwClosedWidthTape 0 xs
  | width,some k::xs=>0<width ∧ nativePgwClosedWidthTape (width-1+k) xs

def nativePgwCountLetters (t : List (Option ℕ)) : List ℕ :=
  t.filterMap id

theorem native_pgw_closed_padding_unique {Q : ℕ} {u v : List (Option ℕ)}
    (hu : nativePgwClosedWidthTape Q u) (hv : nativePgwClosedWidthTape Q v)
    (hLen : u.length=v.length) (h : nativePgwCountLetters u=nativePgwCountLetters v) :
    u=v := by
  induction u generalizing v Q with
  | nil => exact (List.length_eq_zero_iff.mp hLen.symm).symm
  | cons x u ih =>
    cases v with
    | nil => simp at hLen
    | cons y v =>
      have hL : u.length=v.length := by simpa using hLen
      cases x with
      | none =>
        obtain ⟨rfl,hu⟩ := hu
        cases y with
        | none =>
          exact congrArg (List.cons none) (ih hu hv.2 hL (by simpa [nativePgwCountLetters] using h))
        | some _ => exact (Nat.not_lt_zero 0 hv.1).elim
      | some x =>
        cases y with
        | none => exact (Nat.ne_of_gt hu.1 hv.1).elim
        | some y =>
          have h' : x::nativePgwCountLetters u=y::nativePgwCountLetters v := h
          have hxy : x=y := (List.cons.inj h').1
          have hEq : nativePgwCountLetters u=nativePgwCountLetters v := (List.cons.inj h').2
          subst y
          exact congrArg (List.cons (some x)) (ih hu.2 hv.2 hL hEq)

def nativePgwDecodeLabelledRows {V : Type*} :
    List (Option ℕ)→List V→List V→List (V×List V)
  | [],_,_ => []
  | none::xs,Q,U=>nativePgwDecodeLabelledRows xs Q U
  | some _::_,[],_=>[]
  | some k::xs,x::Q,U=>(x,U.take k)::nativePgwDecodeLabelledRows xs (Q++U.take k) (U.drop k)

theorem native_pgw_decode_labelled_rows {V : Type*} (t : List (Option ℕ)) (Q U : List V)
    (h : nativePgwClosedWidthTape Q.length t)
    (hU : U.length=(nativePgwCountLetters t).sum) :
    let L := nativePgwDecodeLabelledRows t Q U
    nativePgwFifoRows L Q ∧ nativePgwFifoCountList L=nativePgwCountLetters t ∧
      nativePgwFifoBirthLabelList L=U := by
  induction t generalizing Q U with
  | nil =>
    have hQ : Q=[] := List.length_eq_zero_iff.mp h
    have hU' : U=[] := List.length_eq_zero_iff.mp hU
    simp [hQ,hU',nativePgwDecodeLabelledRows,nativePgwFifoRows,nativePgwFifoCountList,
      nativePgwCountLetters,nativePgwFifoBirthLabelList]
  | cons a t ih =>
    cases a with
    | none =>
      have hQ : Q=[] := List.length_eq_zero_iff.mp h.1
      have ht : nativePgwClosedWidthTape Q.length t := by rw [hQ]; exact h.2
      have hEq : nativePgwCountLetters (none::t)=nativePgwCountLetters t := rfl
      rw [hEq] at hU
      exact ih Q U ht hU
    | some k =>
      cases Q with
      | nil => exact (Nat.not_lt_zero 0 h.1).elim
      | cons x Q =>
        have hs : U.length=k+(nativePgwCountLetters t).sum := hU
        have hk : k≤U.length := by omega
        have hTake : (U.take k).length=k := by rw [List.length_take,Nat.min_eq_left hk]
        have hTail : nativePgwClosedWidthTape (Q++U.take k).length t := by
          rw [List.length_append,hTake]
          exact h.2
        have hDrop : (U.drop k).length=(nativePgwCountLetters t).sum := by rw [List.length_drop,hs]; omega
        obtain ⟨hF,hCount,hBirth⟩ := ih (Q++U.take k) (U.drop k) hTail hDrop
        dsimp only
        refine ⟨⟨Q,rfl,hF⟩,?_,?_⟩
        · change (U.take k).length::nativePgwFifoCountList
            (nativePgwDecodeLabelledRows t (Q++U.take k) (U.drop k))=k::nativePgwCountLetters t
          rw [hTake,hCount]
        · simp only [nativePgwFifoBirthLabelList,List.map_cons,List.flatten_cons]
          change U.take k++nativePgwFifoBirthLabelList
            (nativePgwDecodeLabelledRows t (Q++U.take k) (U.drop k))=U
          rw [hBirth,List.take_append_drop]

#print axioms native_pgw_closed_padding_unique
#print axioms native_pgw_decode_labelled_rows
end JSP960.CriticalQuery.FixedSample


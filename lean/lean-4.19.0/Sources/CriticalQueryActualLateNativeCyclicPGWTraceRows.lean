module

public import CriticalQueryActualLateNativeCyclicPGWIndexRows
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
open scoped Classical
noncomputable section

def nativePgwTraceLetters (W : ℕ) :
    (n : ℕ)→Path (Option (Fin (W+3))) n→List (Option ℕ)
  | 0,_=>[]
  | n+1,w=>Option.map Fin.val w.1::nativePgwTraceLetters W n w.2

theorem native_pgw_trace_letters_length (W n : ℕ) (w : Path (Option (Fin (W+3))) n) :
    (nativePgwTraceLetters W n w).length=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (nativePgwTraceLetters W n w.2).length+1=n+1
    rw [ih]

theorem native_pgw_trace_letters_injective (W n : ℕ) :
    Function.Injective (nativePgwTraceLetters W n) := by
  induction n with
  | zero => intro x y _; cases x; cases y; rfl
  | succ n ih =>
    rintro ⟨x,u⟩ ⟨y,v⟩ h
    have h' : Option.map Fin.val x::nativePgwTraceLetters W n u =
        Option.map Fin.val y::nativePgwTraceLetters W n v := h
    obtain ⟨he,ht⟩:=List.cons.inj h'
    have hxy : x=y := by
      cases x with
      | none => cases y <;> simp at he ⊢
      | some x =>
        cases y with
        | none => simp at he
        | some y =>
          apply congrArg some
          exact Fin.ext (Option.some.inj (show some x.val=some y.val from he))
    exact Prod.ext hxy (ih ht)

theorem native_pgw_trace_from_final_history (W n : ℕ)
    (h : List (Option (Fin (W+3)))) (w : Path (Option (Fin (W+3))) n) :
    (finalHistory n h w).reverse.map (Option.map Fin.val)=
      h.reverse.map (Option.map Fin.val)++nativePgwTraceLetters W n w := by
  induction n generalizing h with
  | zero => simp [finalHistory,nativePgwTraceLetters]
  | succ n ih =>
    change (finalHistory n (w.1::h) w.2).reverse.map (Option.map Fin.val)=_
    rw [ih,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc]
    rfl

theorem native_pgw_closed_width_from_tape (s W n : ℕ)
    (h : List (Option (Fin (W+3)))) (w : Path (Option (Fin (W+3))) n)
    (hw : nativePgwLiteralTapeGood s W h n w)
    (hEnd : forestPlantedVisibleWidth s W (finalHistory n h w)=0) :
    nativePgwClosedWidthTape (forestPlantedVisibleWidth s W h) (nativePgwTraceLetters W n w) := by
  induction n generalizing h with
  | zero => exact hEnd
  | succ n ih =>
    obtain ⟨x,w⟩ := w
    have hh := ih (x::h) w hw.2 hEnd
    cases x with
    | none =>
      exact ⟨hw.1,hh⟩
    | some a =>
      exact ⟨hw.1.1,hh⟩

theorem native_pgw_literal_sizes_is_letters (W n : ℕ) (w : Path (Option (Fin (W+3))) n) :
    nativePgwLiteralSizes W n w = nativePgwCountLetters (nativePgwTraceLetters W n w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x,w⟩ := w
    cases x with
    | none => exact ih w
    | some a => exact congrArg (List.cons a.val) (ih w)

theorem native_pgw_closed_tape_index_rows (s W n : ℕ)
    (w : Path (Option (Fin (W+3))) n) (hw : nativePgwLiteralTapeGood s W [] n w)
    (hEnd : forestPlantedVisibleWidth s W (finalHistory n [] w)=0) :
    let u := nativePgwTraceLetters W n w
    let L := nativePgwIndexRows 0 s u
    nativePgwFifoRows L (List.range' 0 s) ∧
      nativePgwFifoCountList L=nativePgwLiteralSizes W n w ∧
      nativePgwIndexParentPairs L=(forestPlantedOrdinalFromTape s W n w).parentPairs := by
  intro u L
  have h := native_pgw_closed_width_from_tape s W n [] w hw hEnd
  change nativePgwClosedWidthTape s u at h
  have hQ := native_pgw_index_rows_queue 0 s (Nat.zero_le s) u
  refine ⟨hQ (by simpa using h),?_,?_⟩
  · rw [native_pgw_literal_sizes_is_letters]
    exact native_pgw_index_rows_cons_count _ _ _
  · change _=((finalHistory n [] w).reverse.map (Option.map Fin.val) |>.foldl
      ForestPlantedOrdinalFrame.step (ForestPlantedOrdinalFrame.empty s)).parentPairs
    rw [native_pgw_trace_from_final_history]
    change _=(u.foldl ForestPlantedOrdinalFrame.step (ForestPlantedOrdinalFrame.empty s)).parentPairs
    rw [native_pgw_frame_fold_index_pairs]
    simp [ForestPlantedOrdinalFrame.empty,L]

#print axioms native_pgw_closed_tape_index_rows
end
end JSP960.CriticalQuery.FixedSample


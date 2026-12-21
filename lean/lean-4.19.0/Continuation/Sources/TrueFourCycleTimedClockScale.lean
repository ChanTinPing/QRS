module

public import BookJointSurvivalTimeline
@[expose] public section

/-! Pointwise coupling: multiply every used clock and the horizon by the
same positive value. Even eager read order is preserved, also on ties. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.InvocationProgram

variable {O C V W : Type*} [LinearOrder V] [LinearOrder W]

theorem ordered_clock_embedding (f : V ↪o W) (get : O → V) (xs : List O) :
    (ordered get xs).map (fun p => (p.1,f p.2)) = ordered (f ∘ get) xs := by
  unfold ordered
  rw [List.map_mergeSort (s:=fun a b : O×W => decide (a.2≤b.2))]
  · simp only [List.map_map,Function.comp_def]
  · intro a _ b _
    simp only [f.le_iff_le]

theorem timedBatch_clock_embedding (f : V ↪o W)
    (run : O → V → List (Action C O) × Bool)
    (run' : O → W → List (Action C O) × Bool)
    (hRun : ∀ o s, run' o (f s) = run o s)
    (c : C) (t : V) (xs : List (O × V)) :
    timedBatch run' c (f t) (xs.map (fun p => (p.1,f p.2))) =
      timedBatch run c t xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
      obtain ⟨o,v⟩ := p
      simp only [List.map_cons, timedBatch,f.lt_iff_lt,hRun,ih]

theorem timed_clock_embedding (f : V ↪o W)
    (get : O → V) (cat : C → List O) (next : O → C)
    (fuel : ℕ) (c : C) (t : V) :
    timed (f ∘ get) cat next fuel c (f t) = timed get cat next fuel c t := by
  induction fuel generalizing c t with
  | zero => rfl
  | succ k ih =>
      simp only [timed,← ordered_clock_embedding f get (cat c)]
      rw [timedBatch_clock_embedding f _ _ (fun o s => ih (next o) s)]

end JSP960.TrueFourCycle

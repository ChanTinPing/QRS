module

public import BookJointSurvivalTimeline
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.InvocationProgram
open JSP960.BookSingleSurvival.Eager
variable {O C V : Type*} [LinearOrder V]

/-- Only visited children need to agree, not all eligible children. -/
private theorem timedBatch_congr_on_emitted_reads
    (x y : O → V → List (Action C O) × Bool) (c : C) (t : V) (ls : List (O×V))
    (h : ∀ o v, (o,v) ∈ ls → v<t →
      (∀ k ∈ reads (x o v).1, k ∈ reads (timedBatch x c t ls).1) →
      x o v = y o v) :
    timedBatch x c t ls = timedBatch y c t ls := by
  induction ls with
  | nil => rfl
  | cons p ls ih =>
    rcases p with ⟨a,w⟩
    by_cases hw : w<t
    · have he : x a w = y a w := by
        apply h a w List.mem_cons_self hw
        intro k hk
        cases hb : (x a w).2 <;> simp_all [timedBatch, reads_append]
      cases hb : (x a w).2
      · have ht : timedBatch x c t ls = timedBatch y c t ls := by
          apply ih
          intro o v ho hv hsub
          apply h o v (List.mem_cons_of_mem _ ho) hv
          intro k hk
          simp [timedBatch,hw,hb,reads_append,hsub k hk]
        simp only [timedBatch,hw,if_true,←he,hb,if_false,ht]
      · simp only [timedBatch,hw,if_true,←he,hb]
    · have ht : timedBatch x c t ls = timedBatch y c t ls := by
        apply ih
        intro o v ho hv hsub
        apply h o v (List.mem_cons_of_mem _ ho) hv
        simpa [timedBatch,hw] using hsub
      simp [timedBatch,hw,ht]

/-- Full physical invocation chronology, rather than only projected
addresses or acceptance bits, is fixed by the actual eager reads. -/
theorem higher_timed_congr_on_reads (x y : O→V) (catalog : C→List O) (next : O→C)
    (j : ℕ) (c : C) (t : V)
    (h : ∀ o ∈ reads (timed x catalog next j c t).1, y o = x o) :
    timed x catalog next j c t = timed y catalog next j c t := by
  induction j generalizing c t with
  | zero => rfl
  | succ j ih =>
    let L := ordered x (catalog c)
    let X := fun o v => timed x catalog next j (next o) v
    have hMain : ∀ o ∈ catalog c, y o = x o := by
      intro o ho
      apply h o
      simp only [timed,reads_append,reads_readsMap,List.mem_append]
      exact Or.inl ho
    have hL : ordered y (catalog c) = L := by
      unfold ordered L
      congr 1
      apply List.map_congr_left
      intro o ho
      exact congrArg (fun v => (o,v)) (hMain o ho)
    simp only [timed,hL]
    apply congrArg (fun q : List (Action C O) × Bool =>
      ((catalog c).map (Action.read c)++q.1,q.2))
    apply timedBatch_congr_on_emitted_reads
    intro o v _ _ hsub
    apply ih (next o) v
    intro k hk
    apply h k
    simp only [timed,reads_append,reads_readsMap,List.mem_append]
    exact Or.inr (hsub k hk)

#print axioms higher_timed_congr_on_reads
end JSP960.TrueFourCycle

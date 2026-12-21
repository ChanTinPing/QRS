module

public import TrueFourCycleNativeDynamicLateIntegral
public import TrueFourCycleAnnotatedMeasuredTransfer
@[expose] public section

/-! The exact first-read permutation transports not just the
stopped Boolean/geometry output, but *every measured pin clock*
actually read before the stop. This permits time-simplex
restrictions using the old physical bank in the same joint law. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.FirstRead
open Set MeasureTheory
noncomputable section
variable {O K : Type*} [DecidableEq O] [DecidableEq K]

theorem trace_inverse_preserves_seen_physical
    (kind : O→K) (s : Seen O K) (L : List O) (k : K)
    (h : s k≠none) :
    traceInversePerm kind s L (.inr k)=.inr k := by
  induction L generalizing s with
  | nil => rfl
  | cons o tail ih =>
    cases hs : s (kind o) with
    | none =>
      have hK : kind o≠k := fun hEq=>h (hEq ▸ hs)
      unfold traceInversePerm
      rw [hs,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne]
      · exact ih (remember s (kind o) o) (by simpa [remember_else hK.symm] using h)
      · intro hh
        cases hh
      · exact fun hh=>hK (Sum.inr.inj hh).symm
    | some p =>
      by_cases he : p=o
      · simpa only [traceInversePerm,hs,he,if_true] using ih s h
      · simp [traceInversePerm,hs,he]

theorem trace_inverse_fresh_logical_is_its_physical
    (kind : O→K) (s : Seen O K) (L : List O)
    (hCompat : CompatibleReads kind s L) (hNonAlias : NoConflict kind L)
    (q : O) (hq : q∈L) (hNew : s (kind q)=none) :
    traceInversePerm kind s L (.inl q)=.inr (kind q) := by
  induction L generalizing s with
  | nil => cases hq
  | cons o tail ih =>
    have hTail : NoConflict kind tail := fun a ha b hb hab=>
      hNonAlias a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab
    have hRetain : CompatibleReads kind s tail := fun a ha p hp=>
      hCompat a (List.mem_cons_of_mem _ ha) p hp
    have ho : o∈o::tail := List.mem_cons_self
    rcases List.mem_cons.mp hq with rfl|hq
    · unfold traceInversePerm
      rw [hNew,Equiv.trans_apply,Equiv.swap_apply_left]
      exact trace_inverse_preserves_seen_physical kind (remember s (kind q) q) tail (kind q)
        (by simp [remember])
    · cases hs : s (kind o) with
      | none =>
        by_cases hEq : q=o
        · subst o
          unfold traceInversePerm
          rw [hNew,Equiv.trans_apply,Equiv.swap_apply_left]
          exact trace_inverse_preserves_seen_physical kind (remember s (kind q) q) tail (kind q)
            (by simp [remember])
        · have hSep : kind q≠kind o := fun he=>
            hEq (hNonAlias q (List.mem_cons_of_mem _ hq) o ho he)
          let u := remember s (kind o) o
          have hC : CompatibleReads kind u tail := by
            intro a ha p hp
            by_cases he : kind a=kind o
            · have hAO := hNonAlias a (List.mem_cons_of_mem _ ha) o ho he
              rw [he,show u (kind o)=some o by simp [u,remember]] at hp
              exact (hAO.trans (Option.some.inj hp)).symm
            · exact hRetain a ha p (by simpa only [u,remember_else he] using hp)
          have hN : u (kind q)=none := by simpa only [u,remember_else hSep] using hNew
          unfold traceInversePerm
          rw [hs,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne]
          · exact ih u hC hTail hq hN
          · exact fun h=>hEq (Sum.inl.inj h)
          · intro hh
            cases hh
      | some p =>
        have hp := hCompat o ho p hs
        simpa only [traceInversePerm,hs,hp,if_true] using ih s hRetain hTail hq hNew

theorem first_read_decode_transports_actual_pin
    {A V : Type*} (kind : O→K) (P : Program O V A) (x : Tape O K V)
    (hN : NoConflict kind (P.run (fun o=>x (.inr (kind o)))).1)
    (q : O) (hq : q∈(P.run (fun o=>x (.inr (kind o)))).1) :
    decode kind P (fun _=>none) x (.inl q)=x (.inr (kind q)) := by
  have hTrace := trace_inverse_fresh_logical_is_its_physical kind (fun _=>none)
    (P.run (fun o=>x (.inr (kind o)))).1 (fun _ _ _ h=>by cases h) hN q hq rfl
  have hGen : decode kind P (fun _=>none) x =
      x∘traceInversePerm kind (fun _=>none) (P.run (fun o=>x (.inr (kind o)))).1 := by
    have hAll (P : Program O V A) (s : Seen O K) : decode kind P s x =
        x∘traceInversePerm kind s (P.run (fun o=>x (.inr (kind o)))).1 := by
      induction P generalizing s with
      | stop a => rfl
      | ask o cont ih =>
        cases h : s (kind o) with
        | none =>
          simp only [decode,h,Program.run,traceInversePerm,exchange,Function.comp_def,Equiv.trans_apply]
          rw [ih (x (.inr (kind o))) (remember s (kind o) o)]
          rfl
        | some p =>
          by_cases hp : p=o
          · simp [decode,h,hp,Program.run,traceInversePerm,ih]
          · simp [decode,h,hp,Program.run,traceInversePerm]
    exact hAll P _
  rw [hGen,Function.comp_apply,hTrace]

set_option maxHeartbeats 2400000 in
theorem first_read_exact_tape_coupling_with_all_measured_pins
    {A : Type*} [Fintype O] [Fintype K]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (kind : O→K) (P : Program O ℝ A)
    (hTrace : MeasurableFibers (fun x : Tape O K ℝ=>
      (P.run (fun o=>x (.inr (kind o)))).1))
    (hFree : ∀ x : Tape O K ℝ,NoConflict kind (P.run (fun o=>x (.inr (kind o)))).1) :
    ∃ F : Tape O K ℝ→Tape O K ℝ,
      MeasurePreserving F (JSP960.PriorityClockLaw.clockMeasure μ) (JSP960.PriorityClockLaw.clockMeasure μ) ∧
      ∀ x : Tape O K ℝ,
        let phy := fun o=>x (.inr (kind o))
        let log := fun o=>F x (.inl o)
        P.run phy=P.run log ∧ ∀ q∈(P.run phy).1,phy q=log q := by
  let F := decode kind P (fun _=>none)
  have hMeas := decode_measurable_of_trace kind P (fun _=>none) hTrace
  have hLaw := coordinate_equiv_preserves μ (tapeEquiv kind P (fun _=>none)).symm hMeas
    (fun x=>⟨traceInversePerm kind (fun _=>none)
      (P.run (fun o=>x (.inr (kind o)))).1,decode_as_trace_permutation kind P _ x⟩)
  exact ⟨F,hLaw,fun x=>⟨(decode_run_eq_of_noConflict kind P x (hFree x)).symm,
    fun q hq=>(first_read_decode_transports_actual_pin kind P x (hFree x) q hq).symm⟩⟩

end
end JSP960.TrueFourCycle


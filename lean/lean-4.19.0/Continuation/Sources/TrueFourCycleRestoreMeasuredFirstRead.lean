module

public import TrueFourCycleNativeMeasuredPinCoupling
public import BookJointSurvivalEarlierBlock
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival.FirstRead JSP960.BookJointSurvival.Timeline
open MeasureTheory
noncomputable section

variable {O K C X : Type*}

/-- Read every root row, even if an earlier root dies. This is deliberately
    not the short-circuit book survival program. -/
def restoreAllScanners (children : O→List O) (j : ℕ) (t : ℝ) :
    List (List O) → Program O ℝ (List Bool)
  | [] => .stop []
  | os::rest => bind (scanner children j t os) (fun b=>
      bind (restoreAllScanners children j t rest) (fun bs=>.stop (b::bs)))

theorem restore_all_scanners_cons (children : O→List O) (j : ℕ) (t : ℝ)
    (x : O→ℝ) (os : List O) (rest : List (List O)) :
    (restoreAllScanners children j t (os::rest)).run x =
      (((scanner children j t os).run x).1 ++ ((restoreAllScanners children j t rest).run x).1,
        ((scanner children j t os).run x).2 :: ((restoreAllScanners children j t rest).run x).2) := by
  simp only [restoreAllScanners,run_bind,Program.run,List.append_nil]

theorem restore_all_scanner_measurable [Fintype O] [MeasurableSpace X]
    (get : X→O→ℝ) (hGet : ∀ o,Measurable (fun x=>get x o))
    (children : O→List O) (j : ℕ) (t : ℝ) (roots : List (List O)) :
    MeasurableFibers (fun x=>(restoreAllScanners children j t roots).run (get x)) := by
  induction roots with
  | nil => exact MeasurableFibers.const ([],[])
  | cons os rest ih =>
    have hf := scanner_measurable get hGet children j (fun _ : X=>t) measurable_const os
    have hSel := hf.select
      (fun a x=> (a.1 ++ ((restoreAllScanners children j t rest).run (get x)).1,
        a.2 :: ((restoreAllScanners children j t rest).run (get x)).2))
      (fun a=>ih.comp (fun b=>(a.1++b.1,a.2::b.2)))
    simpa only [restore_all_scanners_cons] using hSel

theorem restore_single_scanner_reads_in_all (children : O→List O) (j : ℕ) (t : ℝ)
    (x : O→ℝ) (roots : List (List O)) (os : List O) (ho : os∈roots) :
    ((scanner children j t os).run x).1 ⊆ ((restoreAllScanners children j t roots).run x).1 := by
  induction roots with
  | nil => simp at ho
  | cons xs rest ih =>
    intro o ho'
    rw [restore_all_scanners_cons]
    rcases List.mem_cons.mp ho with rfl|hm
    · exact List.mem_append_left _ ho'
    · exact List.mem_append_right _ (ih hm ho')

/-- The larger OFF trace observes all clocks needed by any smaller query of a
    declared root, including a cutoff supplied later by an untouched gate mark. -/
theorem restore_replay_all_off_horizons (catalog : C→List O) (next : O→C) (j : ℕ)
    (t : ℝ) (x y : O→ℝ) (roots : List C) (r : C) (hr : r∈roots) (s : ℝ) (hs : s≤t)
    (hPin : ∀ o∈((restoreAllScanners (catalog ∘ next) j t (roots.map catalog)).run x).1, x o=y o) :
    (timed x catalog next j r s).2=(timed y catalog next j r s).2 := by
  have hReads : ((scanner (catalog ∘ next) j t (catalog r)).run x).1 ⊆
      ((restoreAllScanners (catalog ∘ next) j t (roots.map catalog)).run x).1 :=
    restore_single_scanner_reads_in_all _ _ _ _ _ _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  have hSmall : ((scanner (catalog ∘ next) j s (catalog r)).run x).1 ⊆
      ((scanner (catalog ∘ next) j t (catalog r)).run x).1 := by
    have hEarly := congrArg Prod.fst (timed_reads x catalog next j r s)
    have ht := congrArg Prod.fst (timed_reads x catalog next j r t)
    rw [←hEarly,←ht]
    obtain ⟨tail,he⟩ := timed_lower_prefix x catalog next j r s t hs
    rw [←he,reads_append]
    exact fun o ho=> List.mem_append_left _ ho
  have he := run_congr_on_reads (scanner (catalog ∘ next) j s (catalog r)) x y
    (fun o ho=>(hPin o (hReads (hSmall ho))).symm)
  exact (congrArg Prod.snd (timed_reads x catalog next j r s)).trans
    ((congrArg Prod.snd he).symm.trans (congrArg Prod.snd (timed_reads y catalog next j r s)).symm)

variable [Fintype O] [Fintype K] [DecidableEq O] [DecidableEq K]

/-- No conditioning on a realized clean word: the decoder preserves the full
    iid law globally, and pin agreement is asserted only on conflict-free words. -/
theorem restore_first_read_measured_on_good {A : Type*}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (kind : O→K) (P : Program O ℝ A)
    (hTrace : MeasurableFibers (fun x : Tape O K ℝ=>
      (P.run (fun o=>x (.inr (kind o)))).1)) :
    ∃ F : Tape O K ℝ → Tape O K ℝ,
      MeasurePreserving F (PriorityClockLaw.clockMeasure μ) (PriorityClockLaw.clockMeasure μ) ∧
      ∀ x : Tape O K ℝ,
        let phy := fun o=>x (.inr (kind o))
        let log := fun o=>F x (.inl o)
        NoConflict kind (P.run phy).1 →
          P.run phy=P.run log ∧ ∀ q∈(P.run phy).1,phy q=log q := by
  let F := decode kind P (fun _=>none)
  have hMeas := decode_measurable_of_trace kind P (fun _=>none) hTrace
  have hLaw := coordinate_equiv_preserves μ (tapeEquiv kind P (fun _=>none)).symm hMeas
    (fun x=>⟨traceInversePerm kind (fun _=>none)
      (P.run (fun o=>x (.inr (kind o)))).1,decode_as_trace_permutation kind P _ x⟩)
  exact ⟨F,hLaw,fun x hFree=>⟨(decode_run_eq_of_noConflict kind P x hFree).symm,
    fun q hq=>(first_read_decode_transports_actual_pin kind P x hFree q hq).symm⟩⟩

end
end JSP960.TrueFourCycle

module

public import SATEnergyOneCapApprox
public import SATEnergyActualRepairConverges
@[expose] public section

/-!
# Backward choice of separate path caps, with an exact probability budget

Choose the last round cap against the exact prefix, then use finite
read continuity to replace the previous round, and repeat. Different
rounds may need different caps. Agreement in probability is proved
on the same named planted world; this is not a local weak limit of the
finite planted factory itself.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter Finset
namespace Response.SATModel.EnergyBridge

section Agree
variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableEq A]
    (μ : Measure X) [IsFiniteMeasure μ]
    (F : ℕ → X → A) (G : X → A)
    (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (h : ∀ x,∀ᶠ n in Filter.atTop,F n x = G x)

include hF hG h in
theorem eventually_pointwise_exists_small_error {ε : ℝ≥0∞} (hε : 0<ε) :
    ∃ m, μ {x | F m x ≠ G x} < ε := by
  let bad := fun n : ℕ => {x | F n x ≠ G x}
  let tail := fun n : ℕ => ⋃ (m : ℕ) (_ : n≤m),bad m
  have hb (m : ℕ) : MeasurableSet (bad m) := ((hF m).eq hG).not.setOf
  have ht (n : ℕ) : MeasurableSet (tail n) :=
    MeasurableSet.iUnion (fun m => MeasurableSet.iUnion (fun _ => hb m))
  have ha : Antitone tail := by
    intro i j hij x hx
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hjk,hk⟩ := Set.mem_iUnion.mp hk
    exact Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨hij.trans hjk,hk⟩⟩
  have hZero : (⋂ n,tail n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨m,hm⟩ := eventually_atTop.mp (h x)
    have hh := Set.mem_iInter.mp hx m
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hh
    obtain ⟨hmk,hk⟩ := Set.mem_iUnion.mp hk
    exact hk (hm k hmk)
  have htn := tendsto_measure_iInter_atTop (μ:=μ) (fun n => (ht n).nullMeasurableSet)
    ha ⟨0,measure_ne_top μ (tail 0)⟩
  rw [hZero,measure_empty] at htn
  obtain ⟨m,hm⟩ := ((tendsto_order.1 htn).2 ε hε).exists
  exact ⟨m,(measure_mono (fun x hx => Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨le_rfl,hx⟩⟩)).trans_lt hm⟩
end Agree

def replayClockCaps (w : RootClockWorld) : ℕ → List ℕ → ActualHistory → ActualHistory
  | _,[],H => H
  | r,m::rest,H => replayClockCaps w (r+1) rest (capWrite w r m H)

theorem replayClockCaps_append (w : RootClockWorld) (r : ℕ) (S T : List ℕ) (H : ActualHistory) :
    replayClockCaps w r (S++T) H =
      replayClockCaps w (r+S.length) T (replayClockCaps w r S H) := by
  induction S generalizing r H with
  | nil => simp [replayClockCaps]
  | cons m S ih =>
    simp only [List.cons_append,List.length_cons,replayClockCaps]
    rw [ih,show r+1+S.length = r+(S.length+1) by omega]

section Approximate
variable (μ : Measure RootClockWorld) [IsFiniteMeasure μ]

theorem physicalClock_caps_approx (n : ℕ) {ε : ℝ≥0∞} (hε : 0<ε)
    (F : RootClockWorld → ActualHistory → Bool)
    (hF : ∀ w,ClockFiniteRead w (F w))
    (hm : ∀ H : RootClockWorld → ActualHistory,historyMeasurable H → Measurable (fun w => F w (H w))) :
    ∃ caps : List ℕ,caps.length=n ∧
      μ {w | F w (replayClockCaps w 0 caps (actualClockHistory w 0)) ≠ F w (actualClockHistory w n)} < ε := by
  induction n generalizing F ε with
  | zero =>
    refine ⟨[],rfl,?_⟩
    simpa [replayClockCaps] using hε
  | succ n ih =>
    have he : 0<ε/2 := ENNReal.half_pos hε.ne'
    let Fm := fun m w => F w (capWrite w n m (actualClockHistory w n))
    let G := fun w => F w (actualClockHistory w (n+1))
    obtain ⟨m,hM⟩ := eventually_pointwise_exists_small_error μ Fm G
      (fun m => hm _ (capWrite_measurable _ (actualClockHistory_measurable n) n m))
      (hm _ (actualClockHistory_measurable (n+1))) (fun w => (hF w).one_cap_eventually n) he
    let F' := fun w H => F w (capWrite w n m H)
    obtain ⟨S,hS,hI⟩ := ih he F' (fun w => (hF w).capContinuation n m)
      (fun H hH => hm _ (capWrite_measurable H hH n m))
    refine ⟨S++[m],by simp [hS],?_⟩
    let B := {w | F' w (replayClockCaps w 0 S (actualClockHistory w 0)) ≠ F' w (actualClockHistory w n)}
    let C := {w | Fm m w ≠ G w}
    have hU : {w | F w (replayClockCaps w 0 (S++[m]) (actualClockHistory w 0)) ≠
        F w (actualClockHistory w (n+1))} ⊆ B∪C := by
      intro w hw
      by_contra hx
      have hB : F' w (replayClockCaps w 0 S (actualClockHistory w 0)) = F' w (actualClockHistory w n) :=
        Classical.byContradiction (fun he => hx (Or.inl he))
      have hC : Fm m w = G w := Classical.byContradiction (fun he => hx (Or.inr he))
      apply hw
      rw [replayClockCaps_append,hS,Nat.zero_add]
      exact hB.trans hC
    exact ((measure_mono hU).trans (measure_union_le _ _)).trans_lt
      ((ENNReal.add_lt_add hI hM).trans_eq (ENNReal.add_halves ε))
end Approximate

#print axioms eventually_pointwise_exists_small_error
#print axioms physicalClock_caps_approx
end Response.SATModel.EnergyBridge

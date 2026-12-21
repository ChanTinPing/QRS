module

public import SATEnergyFinitePathRead
public import SATEnergyActualMicrobatchMeasurable
@[expose] public section

/-!
# Replacing one exact round before a finite continuation

Finite truncations are chosen backwards, so this lemma needs no
monotonicity of a later round in the previous history. Once a later
read is finite, one earlier exact round can be replaced by its
bounded path search with eventually zero change at that sample.
-/
noncomputable section
open scoped Classical
open MeasureTheory Filter Finset
namespace Response.SATModel.EnergyBridge

def capWrite (w : RootClockWorld) (r m : ℕ) (H : ActualHistory) : ActualHistory :=
  writeActualRound H r (physicalRoundPath w H r m)

theorem capWrite_supported (w : RootClockWorld) (H : ActualHistory) (r m : ℕ)
    (hs : physicalHistorySupported w H) : physicalHistorySupported w (capWrite w r m H) := by
  intro e t he
  by_cases ht : t=r
  · have h : physicalRoundPath w H r m e := by
      unfold capWrite writeActualRound at he
      rwa [ite_eq_left ht] at he
    exact boundedPath_is_physical _ _ _ _ _ h
  · unfold capWrite writeActualRound at he
    rw [ite_eq_right ht] at he
    exact hs _ _ he

theorem capWrite_cell_read (w : RootClockWorld) (r m : ℕ) (e : ActualRootPort) (t : ℕ) :
    ClockFiniteRead w (fun H => capWrite w r m H e t) := by
  by_cases h : t=r
  · simpa only [capWrite,writeActualRound,ite_eq_left h] using
      (ClockFiniteRead.readBoundedPath (w:=w) r m e)
  · simpa only [capWrite,writeActualRound,ite_eq_right h] using
      (ClockFiniteRead.applyCell (w:=w) e t)

namespace ClockFiniteRead
variable {A : Sort*} {w : RootClockWorld} {F : ActualHistory → A}

theorem precompose (hF : ClockFiniteRead w F) (G : ActualHistory → ActualHistory)
    (hG : ∀ H,physicalHistorySupported w H → physicalHistorySupported w (G H))
    (hCell : ∀ e t,ClockFiniteRead w (fun H => G H e t)) :
    ClockFiniteRead w (fun H => F (G H)) := by
  obtain ⟨S,hS⟩ := hF
  choose T hT using (fun z : ActualRootPort × ℕ => hCell z.1 z.2)
  refine ⟨S.biUnion T,fun H K hH hK h => ?_⟩
  apply hS (G H) (G K) (hG H hH) (hG K hK)
  intro z hz
  exact hT z H K hH hK (fun k hk => h k (Finset.mem_biUnion.mpr ⟨z,hz,hk⟩))

theorem capContinuation (hF : ClockFiniteRead w F) (r m : ℕ) :
    ClockFiniteRead w (fun H => F (capWrite w r m H)) :=
  hF.precompose _ (fun H => capWrite_supported w H r m) (capWrite_cell_read w r m)

theorem one_cap_eventually (hF : ClockFiniteRead w F) (r : ℕ) :
    ∀ᶠ m in Filter.atTop,
      F (capWrite w r m (actualClockHistory w r)) = F (actualClockHistory w (r+1)) := by
  obtain ⟨S,hS⟩ := hF
  have hE : ∀ᶠ m in Filter.atTop,∀ z∈S,
      capWrite w r m (actualClockHistory w r) z.1 z.2 = actualClockHistory w (r+1) z.1 z.2 := by
    rw [eventually_all_finset]
    intro z _
    by_cases h : z.2=r
    · simp only [capWrite,writeActualRound,ite_eq_left h]
      have hW : actualClockHistory w (r+1) z.1 z.2 = trueRound w (actualClockHistory w r) r z.1 := by
        rw [h,actualClockHistory_writes]
      rw [hW]
      exact boundedPath_eventually_exact w (actualClockHistory w r) r z.1
    · exact Eventually.of_forall (fun _ => by rw [capWrite,writeActualRound,ite_eq_right h,
        actualClockHistory_preserves _ _ _ h])
  apply hE.mono
  intro m hm
  exact hS _ _ (capWrite_supported w _ r m (actualClockHistory_is_physical w r))
    (actualClockHistory_is_physical w (r+1)) hm
end ClockFiniteRead

theorem physicalRoundPath_measurable (H : RootClockWorld → ActualHistory) (hm : historyMeasurable H)
    (r m : ℕ) (e : ActualRootPort) :
    Measurable (fun w => physicalRoundPath w (H w) r m e) :=
  pathSupports_measurable (fun w => trueRoundSeed w (H w) r) (fun w => trueRoundFollow w (H w) r)
    (fun e => Measurable.exists (fun k => (helperReady_measurable H hm r e k).and
      (trueProposal_measurable (namedRootPort e.1 k).1 r _)))
    (fun _ e => Measurable.exists (fun k => (helperReady_measurable H hm r e k).and measurable_const)) m e

theorem capWrite_measurable (H : RootClockWorld → ActualHistory) (hm : historyMeasurable H)
    (r m : ℕ) : historyMeasurable (fun w => capWrite w r m (H w)) := by
  intro e t
  by_cases ht : t=r
  · simpa only [capWrite,writeActualRound,ite_eq_left ht] using physicalRoundPath_measurable H hm r m e
  · simpa only [capWrite,writeActualRound,ite_eq_right ht] using hm e t

#print axioms capWrite_supported
#print axioms ClockFiniteRead.one_cap_eventually
#print axioms capWrite_measurable
end Response.SATModel.EnergyBridge

module

public import TrueFourCycleEffectiveNativeProbeAlignment
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
noncomputable section

def SeparatedEffectivePath.probeReflect {L : ℕ} (P : SeparatedEffectivePath L) :
    SeparatedEffectivePath L where
  spokeDeaths i := P.spokeDeaths i.rev
  factorMarks i := P.factorMarks i.rev
  sideDeaths i := P.sideDeaths i.rev

theorem effective_probe_reflect_left_steps {L : ℕ} (P : SeparatedEffectivePath L) :
    P.probeReflect.leftSteps=P.rightSteps := by
  unfold SeparatedEffectivePath.leftSteps SeparatedEffectivePath.rightSteps
  congr 1
  funext j
  dsimp only [SeparatedEffectivePath.probeReflect]
  have h : j.succ.rev=j.rev.castSucc := by
    apply Fin.ext
    simp
  rw [h]

theorem effective_probe_reflect_lifetimes {L : ℕ} (P : SeparatedEffectivePath L)
    (i : EffectivePathLifeKey L) :
    P.probeReflect.probeTape.2 i=P.probeTape.2 (effectivePathLifeRev i) := by
  cases i <;> rfl

theorem effective_probe_reflect_left_event {L : ℕ} (P : SeparatedEffectivePath L)
    (k : ℕ) (t : ℝ) :
    P.probeReflect.probeTape∈EffectiveLeftProbeEvent k t ↔
      P.probeTape∈EffectiveRightProbeEvent k t := by
  change (EffectiveOrderedMarkPrefix (fun i=>P.factorMarks i.rev) k t ∧
    ∀ i,P.probeReflect.probeTape.2 i∈effectiveDeadlineSet
        (effectiveLeftDeadline (fun i=>P.factorMarks i.rev) k t i)) ↔
      (EffectiveOrderedMarkPrefix (fun i=>P.factorMarks i.rev) k t ∧
        ∀ i,P.probeTape.2 i∈effectiveDeadlineSet (effectiveRightDeadline P.factorMarks k t i))
  simp only [effective_probe_reflect_lifetimes,effectiveRightDeadline]
  constructor
  · rintro ⟨hO,hL⟩
    exact ⟨hO,fun i=>by
      simpa only [effective_path_life_rev_rev] using hL (effectivePathLifeRev i)⟩
  · rintro ⟨hO,hL⟩
    exact ⟨hO,fun i=>by
      simpa only [effective_path_life_rev_rev] using hL (effectivePathLifeRev i)⟩

theorem effective_right_probe_tape_iff {L k : ℕ} (hk : k≤L)
    (P : SeparatedEffectivePath L) (t : ℝ) :
    P.probeTape∈EffectiveRightProbeEvent k t ↔
      (decide (t<P.spokeDeaths (Fin.last L)) && effectiveNativeProbePrefix P.rightSteps t k)=true := by
  have h0 : (0:Fin (L+1)).rev=Fin.last L := by apply Fin.ext; simp
  rw [←effective_probe_reflect_left_event P k t,effective_left_probe_tape_iff hk,
    effective_probe_reflect_left_steps]
  simp only [SeparatedEffectivePath.probeReflect,h0]

#print axioms effective_right_probe_tape_iff
end
end JSP960.TrueFourCycle

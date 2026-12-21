module

public import ERResidualBoth
public import ERResidualTilt
public import ERReportNominationMix
@[expose] public section

/-! The two actual conditioning operations used in a nomination are
visible before the pins. They therefore preserve the conditional
read of every selected physical report. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins
variable {Z₀ Y S : Type} [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
    [Nonempty A] {rev : A → A} {m h H : ℕ} [NeZero H]
    (b : SingleStage rev Z₀ Y S m h H) (T : ℕ) [NeZero T]
    {D : Type} [Fintype D] (tag : S → Y → D)

omit [NeZero H] in
theorem prior_restrict (prior : Probe.Law b.Hidden) (E : Y → Graph S → Prop)
    (f : PhysicalRecord T Y S A → Probe.Law Z₀ → ℝ) :
    let event := keep (fun w : b.Hidden => E (b.label (b.raw w)) (b.state w).adj)
    prob prior event * physicalRead b T (after prior event) f =
      physicalRead b T prior (fun o q => if E o.1 o.2.1 then f o q else 0) := by
  intro event
  let d := fun o : PhysicalRecord T Y S A => if E o.1 o.2.1 then (1:ℝ) else 0
  have tilt := tilt_read (physicalJoint b T prior) (physicalJoint b T (after prior event))
    (prob prior event) d
  suffices h : ∀ F, prob prior event * avg (physicalJoint b T (after prior event)) F =
      avg (physicalJoint b T prior) (fun a => d a.1 * F a) by
    simpa only [physicalRead,d,ite_mul,one_mul,zero_mul] using tilt h f
  intro F
  simp only [physicalJoint,avg_push,avg_mix,bayes,actualPinnedStageEmission]
  apply congrArg (avg prior)
  funext x
  rw [← Probe.scale]
  rfl

omit [NeZero H] [Fintype D] in
theorem nomination_read (r : S) (τ : D)
    (f : PhysicalRecord T Y S A → Probe.Law Z₀ → ℝ) :
    exactNominationWeight b tag r τ *
      physicalRead b T (trulyRootedNomination b tag r τ) f =
    physicalRead b T b.original (fun o q =>
      if tag r o.1 = τ then (if (∀ y, ¬o.2.1 r y) then f o q else 0) else 0) := by
  unfold exactNominationWeight trulyRootedNomination
  rw [mul_assoc]
  have eq := prior_restrict b T (typedNomination b tag r τ) (fun _ G => ∀ y, ¬G r y) f
  refine (congrArg ((prob b.original (keep (publicNomination b tag r τ))) * ·) eq).trans ?_
  refine (prior_restrict b T b.original (fun y _ => tag r y = τ)
    (fun o q => @ite ℝ (∀ y, ¬o.2.1 r y) (Classical.propDecidable _) (f o q) 0)).trans ?_
  apply congrArg (physicalRead b T b.original)
  funext o q
  by_cases h : tag r o.1 = τ <;> simp [h]

omit [NeZero H] in
theorem sum_nomination (r : S) (f : PhysicalRecord T Y S A → Probe.Law Z₀ → ℝ) :
    (∑ τ, exactNominationWeight b tag r τ *
      physicalRead b T (trulyRootedNomination b tag r τ) f) =
    physicalRead b T b.original (fun o q => if (∀ y, ¬o.2.1 r y) then f o q else 0) := by
  simp_rw [nomination_read]
  unfold physicalRead
  dsimp only
  rw [← Response.SATGraph.avg_sum]
  apply congrArg (avg _)
  funext o
  simp

#print axioms sum_nomination
end Response.ERLower.Macro

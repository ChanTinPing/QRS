module

public import ERResidualAnyEmit
public import ERReportActualD2
@[expose] public section

/-! Uniform joint L1 estimate to a guarded old-prefix tape with actual old pins. -/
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

open Response.SATGraph.Pairing Response.Observation
variable [Nonempty A] {l k : ℕ} {d : ℝ}


set_option maxHeartbeats 500000 in
theorem named_guarded (hd : 0 < d) (π : Stars l A k) (rev : A → A)
    (z : Z l) {p₀ : ℝ} (hp : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ (marginal hd π).w a)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ j ≤ N d l i, earlyPairs l i ≤ j*B l →
    ∀ [Nonempty (Slots (j*B l))] [NeZero (depths i)]
      (b : Buffer hd π rev j (firstCount l i j z.val + z.val)
        (hiddenPairs l i+B l) (radius i)) (r : Slots (j*B l))
      [Nonempty (OldSlots (trueNominalStar r z))],
    guardedDistance b.trial (depths i) (trueNominalStar r z) r (true_nominal_root_mem r z)
      (physicalNominationGuard z b r) (radius i+(z.val+1:ℕ)) actualTagOnPublic
      (⟨z,nominalPortAddress r z⟩ : ERPublicSlotType l) ≤ δ := by
  filter_upwards [actual_late_nomination_emission hd π rev z.val hp hp₀,
    (actual_d2_envelope_zero (A:=A) hd l z.val hp).eventually (gt_mem_nhds hδ)] with i step small
  intro j hj lo _ _ b r _
  let R := trueNominalStar r z
  let hr := true_nominal_root_mem r z
  obtain ⟨rare,emit⟩ := step j hj lo z le_rfl b r
  have hc : ((2*(j*B l):ℕ):ℝ) = Fintype.card (Slots (j*B l)) := by
    simp [Slots]
    ring
  refine le_trans ?_ small.le
  exact all_pins b.trial (depths i) R r hr (physicalNominationGuard z b r)
    (radius i+(z.val+1:ℕ)) actualTagOnPublic (⟨z,nominalPortAddress r z⟩ : ERPublicSlotType l)
    (trueNominalSiblings r z) (typed_buffer_safe b _ (physical_nomination_guard_pos z b r) rare) hc emit

#print axioms named_guarded
end Response.ERLower.Macro

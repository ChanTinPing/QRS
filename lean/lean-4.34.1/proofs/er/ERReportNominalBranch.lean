module

public import ERReportTypedGuardedD2
public import ERReportNominalPrior
public import ERReportNominalSiblingIndex
@[expose] public section

/-! Genuine physical fixed-address/type D2 before specializing the
joint emission to actual pins and rerouted pins. The output may carry the complete
hidden word, public label, physical graph, and truthful transcript. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph hiding Slots
open Response.SATGraph.Pairing Response.Observation
open Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A O : Type} [Fintype A] [Fintype O] {d : ℝ} {l k j n H : ℕ}
    {hd : 0 < d} {stars : Stars l A k} {rev : A → A} {a : ℝ}
    (z : Z l) (b : Buffer hd stars rev j (n+z.val) H a)
    (r : Slots (j*B l))

def physicalNominationGuard : Input l A k j → Prop :=
  fun x => actualTagOnPublic r (b.trial.label x) =
    (⟨z,nominalPortAddress r z⟩ : ERPublicSlotType l)

theorem physical_nomination_guard_pos :
    0 < prob b.trial.q (keep (physicalNominationGuard z b r)) := by
  have eq : prob b.trial.q (keep (physicalNominationGuard z b r)) = (tag hd l).w z :=
    actual_nominal_guard_prior hd l b r z
  rw [eq]
  exact (actual_public_degree_floor_pos hd l).trans_le
    (actual_public_degree_floor_le hd l z)

set_option maxHeartbeats 1400000 in
theorem physical_nomination_guarded_emission
    (E F : (x : Input l A k j) → Pairing rev (b.trial.words x) → Probe.Law O)
    (fallback : Input l A k j → Counts (RequestOrbit rev) → Probe.Law O)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (same : ∀ x P, posteriorL1 (E x P) (F x P) ≤ ζ)
    {p₀ L : ℝ} (hH : 0 < H) (hp : 0 < p₀) (hL : 0 < L)
    (hp₀ : ∀ a, p₀ ≤ (Macro.marginal hd stars).w a)
    (hslot : L+1+a ≤ ((2*(j*B l):ℕ):ℝ)*p₀)
    (hdemand : 2*(z.val:ℝ)+a ≤ ((2*(n+z.val):ℕ):ℝ)*p₀)
    (hη : reportSlotTol l j a < p₀)
    (hsmall : reportBufferEps l j H z.val a p₀ L ≤ 1/2)
    (hRare : exposure A l j (n+z.val) a <
      prob b.trial.q (keep (physicalNominationGuard z b r))) :
    let R := trueNominalStar r z
    let Ty := physicalNominationGuard z b r
    let S := typedBufferStage b Ty (physical_nomination_guard_pos z b r) hRare
    let q := prefixLaw S.q S.requests n
    let guard := oldBandEvent (rev:=rev) R S.words S.requests (a+(z.val+1:ℕ))
    posteriorL1
      (actualTypedBranchEmit (T := ERPublicSlotType l) (O := O)
        b.trial actualTagOnPublic
        (fun (x : b.trial.Hidden) _ => E (b.trial.raw x) (b.trial.state x))
        (r,⟨z,nominalPortAddress r z⟩))
      (SATGraph.mix (after q (keep guard))
        (trueShortReattachKernel S R r (true_nominal_root_mem r z) F fallback)) ≤
      4*reportBufferEps l j H z.val a p₀ L +
        2*(exposure A l j (n+z.val) a / prob b.trial.q (keep Ty)) +
        (z.val:ℝ)/Real.sqrt (((n:ℝ)+1)*p₀) +
        ζ +
        2 * (((reportRemainderTol H a+reportSlotTol l j a)/(p₀-reportSlotTol l j a)+
          reportBufferEps l j H z.val a p₀ L)/(1-(reportRemainderTol H a+reportSlotTol l j a)/(p₀-reportSlotTol l j a))) +
        2 * bad q guard := by
  let R := trueNominalStar r z
  exact typed_named_hole_guarded_target_L1 b (physicalNominationGuard z b r)
    R r (true_nominal_root_mem r z) (trueNominalSiblings r z) E F fallback
    hζ same hH hp hL hp₀ hslot hdemand hη hsmall (physical_nomination_guard_pos z b r) hRare

end Response.ERLower.ReportFixed
#print axioms Response.ERLower.ReportFixed.physical_nomination_guard_pos
#print axioms Response.ERLower.ReportFixed.physical_nomination_guarded_emission

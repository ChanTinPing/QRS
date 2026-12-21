module

public import TrueFourCycleRestoreLiteralJobs
public import TrueFourCycleGuardedCappedMixedSeries
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.WitnessMass
open MeasureTheory
noncomputable section

/-- Restores the physical root count in the paid chart without rewriting a
    dependent cutoff index under the catalogue definition. -/
def restoreDecodedCertificate {g : Graph} {os : List Offer} (n B K J : ℕ) (i0 : Fin J)
    (seed : Finset Edge) (seen : Finset ℕ) (x : OfferType os × Fin 1 → ℝ)
    (D η : ℝ) : Prop :=
  ∃ (u : Fin (2*23*(J*K)+1)) (j : Fin 2)
    (code : CappedMixedShape n seed.card u.val j.val (1-j.val) 23 J)
    (S : DecodedCappedMixed u.val),
    decodeCappedMixed seed seen code=some S ∧
    S.support.card=seed.card+1+2*(u.val+1) ∧ S.support⊆g.toFinset ∧
    x∈cappedMixedEvent (g:=g) seed seen B K i0 (fun _ _=>0) code ∧
    (PriorityClockLaw.clockMeasure clockMeasure
      (cappedMixedEvent (W:=1) (g:=g) (os:=os) seed seen B K i0 (fun _ _=>0) code)).toReal ≤
      (1+2*D)^(4*23)*(((2*23*J:ℕ):ℝ)*((1+η)^2*timeBudget D))^u.val/u.val.factorial

theorem restore_decoded_certificate_cast {g : Graph} {os : List Offer} (n B K : ℕ)
    {J J' : ℕ} (h : J=J') (i : Fin J) (seed : Finset Edge) (seen : Finset ℕ)
    (x : OfferType os × Fin 1 → ℝ) (D η : ℝ) :
    restoreDecodedCertificate (g:=g) n B K J i seed seen x D η →
      restoreDecodedCertificate (g:=g) n B K J' (Fin.cast h i) seed seen x D η := by
  subst J'
  exact id

theorem restore_decoded_back_to_physical_roster {g : Graph} {os : List Offer}
    (n B K J : ℕ) (hJ : 0<J) (edges : Fin J↪HostEdge g)
    (seed : Finset Edge) (seen : Finset ℕ) (x : OfferType os×Fin 1→ℝ) (D η : ℝ)
    (h : restoreDecodedCertificate (g:=g) n B K (restoreRimJobs (os:=os) edges B x).length
      ⟨0,by simpa only [restore_rim_job_count] using hJ⟩ seed seen x D η) :
    restoreDecodedCertificate (g:=g) n B K J ⟨0,hJ⟩ seed seen x D η := by
  exact restore_decoded_certificate_cast n B K (restore_rim_job_count edges B x)
    ⟨0,by simpa only [restore_rim_job_count] using hJ⟩ seed seen x D η h

/-- Local certificate width fits the already registered shared-cut padded guard:
    no larger polynomial window and no duplicate global proof. -/
theorem restore_witness_fits_native_width (n J : ℕ) (hJ : J≤5)
    (F : Finset Edge) (hF : F.card≤5) :
    F.card+1+2*(2*23*(J*nativeTerminalDepth n)+1)≤nativeTerminalWidth n := by
  have hw := Nat.mul_le_mul_right (nativeTerminalDepth n) hJ
  unfold nativeTerminalWidth
  omega

end
end JSP960.TrueFourCycle

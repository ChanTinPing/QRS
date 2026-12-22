module

public import TrueFourCycleForwardNamedSlots
public import BookPrivateCavityShapeReplayMass
@[expose] public section

/-! Quantitative clean forward branch payment on the original product
real-clock measure. Time ordering is charged once for the whole
interleaved pair of ancestry arms, rather than once per branch. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 1100000 in
theorem clean_forward_named_probability
    {Root : Type*} {g : Graph} {os : List Offer} {m B : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (key : Fin m ↪ OfferType os) (caller : Fin m → Call Root g os B)
    (k : ℕ) (seen : Finset ℕ) (seed : Finset Edge)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2) (hSeed : seed⊆within seen g.toFinset)
    (hEnabled : ∀ T∈os,enabled seed T=true)
    (hCat : ∀ i,(caller i,key i)∈catalog (caller i))
    (hPrev : ∀ i : Fin m,∀ e∈(physicalCall (caller i)).focus,
      e∈seed ∨ ∃ j : Fin m,j < i ∧ e∈faceEdges (key j).val)
    (hDepth : ∀ i,k+(nextCall (caller i,key i)).history.back.length≤B+1)
    (cert : Set (OfferType os→ℝ))
    (hCert : ∀ x∈cert,Function.Injective x ∧ StrictMono (fun i => x (key i)) ∧
      (∀ i,x (key i)∈Icc (0:ℝ) 1) ∧
      (∀ i,(timed (fun a : Address Root g os B => x a.2) catalog nextCall k
        (nextCall (caller i,key i)) (x (key i))).2=true) ∧
      extraSnapshot (actualPresentation Root g os B hinit) seed seen
        (forwardPaidCompilation (actualPresentation Root g os B hinit) k
          (List.ofFn (forwardNamedJob key caller x)))=∅)
    (D : ℝ) (hD : 0 < D) (β : ℝ≥0∞)
    (hPair : ∀ i : Fin m,∀ t∈Icc (0:ℝ) 1,
      callMass (reducedRoot (forwardNamedBan key) (nextCall (caller i,key i))) k t≤
        β*weightENN D t) :
    PriorityClockLaw.clockMeasure clockMeasure cert ≤
      β^m*(ENNReal.ofReal (timeBudget D))^m*((m.factorial : ℝ≥0∞)⁻¹) := by
  classical
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let lengths := fun _ : Fin 1 => m
  let key' : (Σ j,Fin (lengths j)) ↪ OfferType os := forwardSinglePacket key
  let SA := Address Unit g (trimOffers os (forwardNamedBan key)) B
  let c (i : Fin m) := reducedRoot (forwardNamedBan key) (nextCall (caller i,key i))
  let cut (i : Fin m) (u : CoreTimeArray lengths) := u 0 i
  let kind (p : Σ _ : Fin m,SA) : freeIndices key' := forwardNamedFree key p.2.2
  have hN : ∀ x∈cert,let y := physicalReplay lengths key' x;
      (∀ j,StrictMono (y.1 j)) ∧ (∀ j i,y.1 j i∈Icc (0:ℝ) 1) ∧
      certifiedFiber
        (fun i (z : CoreTimeArray lengths × (freeIndices key'→ℝ)) =>
          (Eager.scanner (fun a : SA => catalog (nextCall a)) k (cut i z.1) (catalog (c i))).run
            (fun a => z.2 (kind ⟨i,a⟩))) kind y := by
    intro x hx y
    obtain ⟨hxI,hMono,hWin,hPos,hZero⟩ := hCert x hx
    have hf := forward_named_slots_certifies hinit key caller x hxI hMono k seen seed hCanon
      hSeed hEnabled hCat hPrev hDepth hPos hZero
    refine ⟨fun j => ?_,fun j i => ?_,?_⟩
    · exact hMono
    · exact hWin i
    · let f : freeIndices key' ↪ OfferType os := ⟨Subtype.val,Subtype.val_injective⟩
      -- First compare the two run lists using the original physical Offer
      -- labels; then forget the labels via the injective free-key map.
      let forget : freeIndices key' ↪ Offer :=
        ⟨fun a => (f a).val,Subtype.val_injective.comp f.injective⟩
      apply forward_certifiedFiber_change_clock_key _ _ _ kind forget (fun _ => rfl)
        () y (fun _ => rfl) hf
  have hM := physical_fixed_certificate_upper_on lengths key' clockMeasure
    (fun (_ : Fin m) (a : SA) => catalog (nextCall a)) (fun i => catalog (c i))
    (fun _ => k) cut (fun i => (measurable_pi_apply i).comp (measurable_pi_apply (0 : Fin 1)))
    kind (Icc (0:ℝ) 1) measurableSet_Icc cert hN (β^m) (weightENN D)
    (weightENN_measurable D)
    (by rw [weighted_clock_mass hD,←weightLaw_univ hD]; exact (weightLaw_univ_pos hD).ne')
    (by rw [weighted_clock_mass hD]; exact ENNReal.ofReal_lt_top)
    (by
      intro u _ hUnit
      simp only [Fin.prod_univ_one]
      calc
        _ ≤ ∏ i : Fin m, β*weightENN D (u 0 i) := by
          apply Finset.prod_le_prod
          intro i _
          exact hPair i _ (hUnit 0 i)
        _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin])
  simpa only [Fin.prod_univ_one,weighted_clock_mass hD,lengths,mul_assoc] using hM

end
end JSP960.TrueFourCycle

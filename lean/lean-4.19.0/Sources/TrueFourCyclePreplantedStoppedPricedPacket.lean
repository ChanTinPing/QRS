module

public import TrueFourCycleActualMixedCappedGeometry
public import TrueFourCycleActualStoppedMixedRawCertificate
public import TrueFourCycleStoppedMixedSupportCap
public import TrueFourCycleStampedWord
public import TrueFourCycleStoppedExactEarlyCode
public import TrueFourCyclePreplantedStoppedCertificate
@[expose] public section

/-! Genuine first-crossing overflow carries a finite priced capped
certificate on its original mixed raw arrays. This is the analogue
of the complete marked packet, except that the last star's two
spokes are counted in the host but not paid by an unexecuted child.
-/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookSingleSurvival.OffPathEnvelope JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookPrivateCavity
open MeasureTheory
open scoped List BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 3900000 in
theorem preplanted_stopped_capped_priced_packet
    {Root : Type*} {g : Graph} {os : List Offer} {B n W : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T) (D : ℕ)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (fallback : Fin Js.length)
    (roots : Set (Call Root g os B)) (hRootSet : ∀ J ∈ Js, J.root ∈ roots)
    (hRoot : ∀ J ∈ Js, (physicalCall J.root).parent = none)
    (hDepth : ∀ J ∈ Js, D+J.root.history.back.length ≤ B+1)
    (prio : MixedJob (Address Root g os B) (Call Root g os B) ℝ → Offer → ℝ)
    (hPrio : ∀ J ∈ Js, J.get = fun o => prio J o.2.val)
    (hInject : ∀ J ∈ Js, Function.Injective (fun o : OfferType os => prio J o.val))
    (seed : Finset Edge) (seen : Finset ℕ)
    (hKinds : ∀ T ∈ os, enabled seed T = true ∨ faceEdges T⊆seed)
    (hRootSeed : ∀ c ∈ roots, (physicalCall c).focus ⊆ seed)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hBound : ∀ e ∈ g.toFinset, e.2 < n)
    (hSeed : seed ⊆ within seen g.toFinset) (hSeedPos : 0 < seed.card)
    (hRoots : ∀ J ∈ Js, coversFocus seen (physicalCall J.root).focus)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (hCap : ∀ J ∈ Js, ¬ rawOfferWalkWithin offers (prio J) D)
    (x : OfferType os × Fin W → ℝ) (replica : Fin Js.length → Offer → Fin W)
    (hRaw : ∀ J : Fin Js.length, prio (Js.get J) = rawReplicaPriority os x (replica J))
    (a : ℕ) (hSparse : ∀ U, (within U seed).card ≤ a*U.card)
    (hInitial : seen.card ≤ 2*seed.card) (q : ℕ)
    {d eta : ℝ} (hd : 0 < d) (hEta : 0 ≤ eta)
    (hLocal : BannedPrivateUpper g os B D d eta (2+2*((2*a+15)*q)))
    (xs : List (Action (Call Root g os B) (Address Root g os B)))
    (hTrace : xs <+: mixedTrace (actualPresentation Root g os B hinit) D Js) :
    let P := actualPresentation Root g os B hinit
    let cap := (2*a+15)*q
    let α := ((2*cap*Js.length : ℕ) : ℝ)*((1+eta)^2*timeBudget d)
    (extraSnapshot P seed seen []).card < q →
    q ≤ (extraSnapshot P seed seen xs).card →
    ∃ (b j k : ℕ) (code : CappedShapeCode n seed.card b j k cap)
      (word : Fin b → Fin Js.length)
      (G : LabelledPlane PhysicalShapeNode) (M X : Finset Edge)
      (hSize : G.shapeBan.card = b),
      j < q ∧ j+k = q ∧ M.card ≤ cap ∧
      decodeCappedShape seed seen code = some (G,M,X) ∧
      X.card = seed.card+q+2*(b+1) ∧ X ⊆ g.toFinset ∧
      b ≤ 2*cap*(Js.length*D) ∧
      let tag := decodeMixedJobWord G hSize fallback word
      mixedPairCertificate (g := g) G seed M B D tag replica x ∧
      (PriorityClockLaw.clockMeasure clockMeasure
        {y : OfferType os × Fin W → ℝ |
          mixedPairCertificate (g := g) G seed M B D tag replica y}).toReal ≤
        (1+2*d)^(4*cap)*α^b/(b.factorial : ℝ) := by
  classical
  intro P cap α hStart hFull
  let hHost := fun T hT f hf => List.mem_toFinset.mpr
    ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
  have H : Chronology P seen xs := by
    obtain ⟨tail,hTail⟩ := hTrace
    exact Chronology.prefix P (hTail.symm ▸ mixedTrace_chronology P D Js seen hRoots)
  obtain ⟨early,late,c,o,hEq,_hz,H₀,new,hJ,hk,F,code,E,hF,hMC,hCode,hBSize,hBounds⟩ :=
    chronological_capped_geometry_with_exact_early P hHost seed seen xs H hCanon hBound hSeed
      hSeedPos offers a hSparse hInitial q hStart hFull
  let L := H₀.birthLog P hHost hCanon hSeed
  let z := visit P c o
  let p := edge (z.pivot false) (z.pivot true)
  let M := L.repairMarks offers ∪ L.cappedExtraMarks z.third new p
  let G := F.mapNodes L.visibleShapeNode
  have hPrefix : early <+: mixedTrace P D Js := (show early <+: xs from ⟨Action.invoke c o::late,hEq.symm⟩).trans hTrace
  let ty := actualBirthType hinit seen early
  let b := (L.retainedBirths M).card
  let extraMarks := L.cappedExtraMarks z.third new p
  have hTy := canonical_actual_birth_verts hinit hHost H₀ hCanon hSeed
  have hOrient := canonical_birthLog_ordered hinit hHost H₀ hCanon hSeed
  have hTyHost := actualBirthTypes_host P H₀
  have hBan := L.shapeBan_eq M F hF hOrient ty hTy
  have hSize : G.shapeBan.card = b := by
    change (F.mapNodes L.visibleShapeNode).shapeBan.card = _
    rw [hBan]
    exact Finset.card_image_of_injective _ (L.birthType_injective ty hTy)
  let src (i : Fin (firstIntroductions seen (timelineVisits P early)).length) :=
    stoppedMixedBirthIndex P D Js seen hPrefix i
  obtain ⟨job,hJob⟩ := allPhysicalBirths_have_job_word ty (L.birthType_injective ty hTy) fallback
    (fun i => ⟨mixedBirthJobTag P D seen Js (src i),mixedBirthJobTag_lt_len P D seen Js (src i)⟩)
  have hJT (i : Fin (firstIntroductions seen (timelineVisits P early)).length) :
      (job (ty i)).val = mixedBirthJobTag P D seen Js (src i) := congrArg Fin.val (hJob i)
  obtain ⟨word,hWord⟩ := mixedJobWord_represents_on_ban G hSize fallback job
  let tag := decodeMixedJobWord G hSize fallback word
  have hCert : mixedPairCertificate (g := g) G seed M B D tag replica x :=
    (mixedPairCertificate_agrees_on_ban G seed M B D replica hWord x).mpr
      (preplanted_stopped_mixed_decoded_raw_certificate hinit D seen Js roots hRootSet hRoots hRoot prio
        hPrio hInject hDepth hCanon seed hSeed hKinds hRootSeed offers hOffer hCap extraMarks
        x job replica hRaw early hPrefix hJT F hF |> fun h => ⟨h.1,h.2.1⟩)
  have hCapB := preplanted_stopped_mixed_retained_birth_count P D seen Js
    (Nat.lt_of_le_of_lt (Nat.zero_le _) fallback.isLt) roots hRootSet hRoots hRoot prio
    (fun _ h => hPrio _ h) hHost hCanon seed hSeed hKinds hRootSeed offers hOffer D hCap
    early hPrefix ty M Finset.subset_union_left hTy (fun i => hOffer _ (hTyHost i))
  have hB : b ≤ 2*cap*(Js.length*D) :=
    hCapB.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hMC))
  have hLocalM : BannedPrivateUpper g os B D d eta (2+2*M.card) := by
    intro row hRow
    apply hLocal row
    intro e he
    exact (hRow e he).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (show M.card≤cap from hMC)) 2)
  have hMass := mixed_pair_certificate_mass_calibrated L M F hF hOrient ty hTy rfl hTyHost
    B D tag replica hd hEta hLocalM
  refine ⟨b,L.extra.card,new.card,code,word,G,M,E,hSize,hJ,hk,hMC,hCode,hBSize,hBounds,hB,hCert,hMass.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hA : 0 ≤ (1+eta)^2*timeBudget d := by
      unfold timeBudget
      exact mul_nonneg (sq_nonneg _) (div_nonneg (Real.log_nonneg (by linarith)) (by positivity))
  change (1+2*d)^(4*M.card)*(((2*M.card*Js.length : ℕ) : ℝ)*((1+eta)^2*timeBudget d))^b ≤
      (1+2*d)^(4*cap)*α^b
  have hCoeff : 1 ≤ 1+2*d := by linarith
  have h₀ : (1+2*d)^(4*M.card) ≤ (1+2*d)^(4*cap) :=
      pow_le_pow_right₀ hCoeff (Nat.mul_le_mul_left _ hMC)
  have hRate : (((2*M.card*Js.length : ℕ) : ℝ)*((1+eta)^2*timeBudget d)) ≤ α := by
      dsimp [α]
      have hNat := Nat.mul_le_mul_right Js.length (Nat.mul_le_mul_left 2 hMC)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hNat) hA
  exact mul_le_mul h₀ (pow_le_pow_left₀ (by positivity) hRate _) (by positivity) (by positivity)

end
end JSP960.TrueFourCycle


module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgePairMass
public import TrueFourCycleStampedWord
public import TrueFourCycleActualRawCertificate
@[expose] public section

/-! A positive-extra genuine mixed signed witness produces a fixed,
priced and decoded packet. It pays only one log-time clock per
physical birth, regardless of the number of ledgers that use it. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.OffPathEnvelope JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open MeasureTheory
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 2600000 in
theorem actual_mixed_pivotal_real_parent_priced_packet
    {Root : Type*} {g : Graph} {os : List Offer} {B W : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T)
    (k : ℕ) (seen : Finset ℕ) (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (fallback : Fin Js.length)
    (roots : Set (Call Root g os B)) (hRootSet : ∀ J ∈ Js, J.root ∈ roots)
    (hSeen : ∀ J ∈ Js, coversFocus seen (physicalCall J.root).focus)
    (hRoot : ∀ J ∈ Js, (physicalCall J.root).parent = none)
    (prio : MixedJob (Address Root g os B) (Call Root g os B) ℝ → Offer → ℝ)
    (hPrio : ∀ J ∈ Js, J.get = fun o => prio J o.2.val)
    (hInject : ∀ J ∈ Js, Function.Injective (fun o : OfferType os => prio J o.val))
    (hDepth : ∀ J ∈ Js, k + J.root.history.back.length ≤ B+1)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset) (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ roots, (physicalCall c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (hCap : ∀ J ∈ Js, ¬ rawOfferWalkWithin offers (prio J) k)
    (x : OfferType os × Fin W → ℝ) (replica : Fin Js.length → Offer → Fin W)
    (hRaw : ∀ J : Fin Js.length, prio (Js.get J) = rawReplicaPriority os x (replica J))
    (left right : Address Root g os B → ℝ) (root : Call Root g os B) (t : ℝ)
    (hLeft : MixedJob.mk left root t ∈ Js) (hRight : MixedJob.mk right root t ∈ Js)
    (target : Offer) (path : List (Address Root g os B))
    (hPath : PairedPivotPath (catalog ∘ nextCall) (fun o => o.2.val) target k left right t (catalog root) path)
    (n a jCap : ℕ) (hSparse : ∀ U, (within U seed).card ≤ a*U.card)
    (hInitial : seen.card ≤ 2*seed.card)
    {d eta : ℝ} (hd : 0 < d) (hEta : 0 ≤ eta)
    (hLocal : BannedRealParentPairUpper g os B k d eta (2+2*((2*a+15)*jCap))) :
    let P := actualPresentation Root g os B hinit
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    let H := mixedTrace_chronology P k Js seen hSeen
    let L := H.birthLog P hHost hCanon hSeed
    let M := pivotMarks L offers target
    let b := (L.retainedBirths M).card
    let j := L.extra.card
    let c := 2*a+15
    let α := ((2*(c*j)*Js.length : ℕ) : ℝ)*((1+eta)^2*timeBudget d)
    (∀ i, L.label i < n) → 0 < j → j ≤ jCap →
    ∃ (stamp : StampedMixedShape n seed.card b j c Js.length)
      (G : LabelledPlane PhysicalShapeNode) (hSize : G.shapeBan.card = b),
      decodeNumericShape seed seen stamp.1 = some (G,L.extra,M) ∧
      let C := G.decodedScaffold seed L.extra
      let tag := decodeMixedJobWord G hSize fallback stamp.2.2
      decodePivotInScaffold C stamp.2.1.1 stamp.2.1.2 = some target ∧
      C.card = seed.card+j+2*b ∧ C ⊆ g.toFinset ∧
      b ≤ 2*(c*j)*(Js.length*k) ∧
      mixedPairCertificate (g := g) G seed M B k tag replica x ∧
      (PriorityClockLaw.clockMeasure clockMeasure
        {y : OfferType os × Fin W → ℝ |
          mixedPairCertificate (g := g) G seed M B k tag replica y}).toReal ≤
        (1+2*d)^(4*(c*j))*α^b/(b.factorial : ℝ) := by
  classical
  intro P hHost H L M b j c α hLabel hj hjCap
  let xs := mixedTrace P k Js
  let extraMarks := faceEdges target ∩ L.ordinary
  let ty := actualBirthType hinit seen xs
  have hTy := canonical_actual_birth_verts hinit hHost H hCanon hSeed
  have hOrient := canonical_birthLog_ordered hinit hHost H hCanon hSeed
  have hTyHost := actualBirthTypes_host P H
  obtain ⟨F,code,u,v,hF,hCode,hCard,hPivot⟩ :=
    actual_mixed_pivotal_scaffold_code P k Js left right root t hLeft hRight target path hPath
      seen hSeen hHost hCanon seed hSeed hEnabled offers a n hSparse hInitial hLabel hj
  let G := F.mapNodes L.visibleShapeNode
  have hBan := L.shapeBan_eq M F hF hOrient ty hTy
  have hSize : G.shapeBan.card = b := by
    change (F.mapNodes L.visibleShapeNode).shapeBan.card = _
    rw [hBan]
    exact Finset.card_image_of_injective _ (L.birthType_injective ty hTy)
  obtain ⟨job,hJob⟩ := allPhysicalBirths_have_job_word ty (L.birthType_injective ty hTy) fallback
    (fun i => ⟨mixedBirthJobTag P k seen Js i,mixedBirthJobTag_lt_len P k seen Js i⟩)
  have hJT (i : Fin (mixedPhysicalBirths P k seen Js).length) :
      (job (ty i)).val = mixedBirthJobTag P k seen Js i := congrArg Fin.val (hJob i)
  obtain ⟨word,hWord⟩ := mixedJobWord_represents_on_ban G hSize fallback job
  let tag := decodeMixedJobWord G hSize fallback word
  have hCert : mixedPairCertificate (g := g) G seed M B k tag replica x :=
    (mixedPairCertificate_agrees_on_ban G seed M B k replica hWord x).mpr
      (actual_mixed_decoded_raw_certificate hinit k seen Js roots hRootSet hSeen hRoot prio
        hPrio hInject hDepth hCanon seed hSeed hEnabled hRoots offers hOffer hCap extraMarks
        x job replica hRaw hJT F hF)
  have hHostC : G.decodedScaffold seed L.extra ⊆ g.toFinset := by
    change (F.mapNodes L.visibleShapeNode).decodedScaffold L.seed L.extra ⊆ _
    rw [L.decodedScaffold_eq M F L.extra hF]
    exact L.scaffold_in_host _ Finset.Subset.rfl
  have hMarks : M.card ≤ c*j := by
    have hMarks₀ := pivotMarks_card L offers target a hSparse
    dsimp [c,j] at ⊢
    rw [show (2*a+15)*L.extra.card = (2*a+12)*L.extra.card + 3*L.extra.card by ring]
    exact hMarks₀.trans (Nat.add_le_add_left (by change 0 < L.extra.card at hj; omega) _)
  have hCapB := actual_mixed_marked_retained_birth_count P k seen Js (Nat.lt_of_le_of_lt (Nat.zero_le _) fallback.isLt) roots hRootSet
    hSeen hRoot prio (fun _ h => hPrio _ h) hHost hCanon seed hSeed hEnabled hRoots offers hOffer k
    hCap extraMarks ty hTy (fun i => hOffer _ (hTyHost i))
  have hB : b ≤ 2*(c*j)*(Js.length*k) :=
    hCapB.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hMarks))
  have hLocalM : BannedRealParentPairUpper g os B k d eta (2+2*M.card) := by
    intro ban hRow
    apply hLocal ban
    intro e he
    exact (hRow e he).trans (by
      have hh : M.card ≤ c*jCap := hMarks.trans (Nat.mul_le_mul_left _ hjCap)
      dsimp only [c] at hh
      omega)
  have hMass := mixed_pair_certificate_mass_real_parent L M F hF hOrient ty hTy rfl hTyHost
    B k tag replica hd hEta hLocalM
  refine ⟨(code,(u,v),word),G,hSize,hCode,hPivot,hCard,hHostC,hB,hCert,hMass.trans ?_⟩
  dsimp only
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hA : 0 ≤ (1+eta)^2*timeBudget d := by
    unfold timeBudget
    exact mul_nonneg (sq_nonneg _) (div_nonneg (Real.log_nonneg (by linarith)) (by positivity))
  change (1+2*d)^(4*M.card) * (((2*M.card*Js.length:ℕ):ℝ)*((1+eta)^2*timeBudget d))^b ≤
    (1+2*d)^(4*(c*j))*α^b
  have hCoeff : 1 ≤ 1+2*d := by linarith
  have h0 : (1+2*d)^(4*M.card) ≤ (1+2*d)^(4*(c*j)) :=
    pow_le_pow_right₀ hCoeff (Nat.mul_le_mul_left _ hMarks)
  have hRate : (((2*M.card*Js.length:ℕ):ℝ)*((1+eta)^2*timeBudget d)) ≤ α := by
    dsimp [α]
    have hNat := Nat.mul_le_mul_right Js.length (Nat.mul_le_mul_left 2 hMarks)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hNat) hA
  exact mul_le_mul h0 (pow_le_pow_left₀ (by positivity) hRate _) (by positivity) (by positivity)

end
end JSP960.TrueFourCycle


module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgePairMass
public import TrueFourCycleActualMixedCappedGeometry
public import TrueFourCycleActualStoppedMixedRawCertificate
public import TrueFourCycleStoppedMixedSupportCap
public import TrueFourCycleStampedWord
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
theorem actual_mixed_capped_real_parent_priced_packet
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
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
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
    (hLocal : BannedRealParentPairUpper g os B D d eta (2+2*((2*a+15)*q))) :
    let P := actualPresentation Root g os B hinit
    let xs := mixedTrace P D Js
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
  intro P xs cap α hStart hFull
  let hHost := fun T hT f hf => List.mem_toFinset.mpr
    ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
  let H : Chronology P seen xs := mixedTrace_chronology P D Js seen hRoots
  obtain ⟨early,late,c,o,K,hEq,hz,hPrev,hBefore,hAfter,hK,hStar,_⟩ :=
    crossing_prefix_and_capped_edges P hHost H hCanon hSeed q hStart hFull
  have hC : Chronology P seen (early++Action.invoke c o::late) := hEq ▸ H
  have hStep : Chronology P seen (early++[Action.invoke c o]) := by
    apply Chronology.prefix (ys := late) P
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hC
  let H₀ := hStep.prefix P
  let L := H₀.birthLog P hHost hCanon hSeed
  have hEx : extraSnapshot P seed seen early = L.extra := H₀.extraSnapshot_eq P hHost hCanon hSeed
  let z := visit P c o
  let new := K \ L.extra
  have hOldMem : L.extra ⊆ K := hEx ▸ hBefore
  have hUnion : L.extra ∪ new = K := Finset.union_sdiff_of_subset hOldMem
  have hk : L.extra.card+new.card=q := by
    rw [show new.card = K.card-L.extra.card from Finset.card_sdiff_of_subset hOldMem, hK]
    have hh := Finset.card_le_card hOldMem
    omega
  have hJ : L.extra.card < q := hEx ▸ hPrev
  have hEnr : L.enrolled = advance P seen early := H₀.birthLog_enrolled P hHost hCanon hSeed
  let p := edge (z.pivot false) (z.pivot true)
  have hCall := hC.at_invoke P
  have hCat := (visit_spec P hCall.1).2
  have hPOrd : z.pivot false < z.pivot true :=
    hCanon _ (List.mem_toFinset.mpr (P.focusInHost _ _ hCat))
  have hp : p ∈ within L.enrolled L.host := by
    have hE := hCall.2 _ hCat
    rw [show p = (z.pivot false,z.pivot true) by exact edge_of_le hPOrd.le]
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (P.focusInHost _ _ hCat),
      hEnr.symm ▸ hE.1,hEnr.symm ▸ hE.2⟩
  have hNewStar (e : Edge) (he : e ∈ new) : e.1 = z.third ∨ e.2 = z.third :=
    hStar e (hEx.symm ▸ he)
  have hNewAt (e : Edge) (he : e ∈ new) : e ∈ within (insert z.third L.enrolled) L.host := by
    have hX := (Finset.mem_sdiff.mp (hAfter (Finset.mem_sdiff.mp he).1)).1
    change e ∈ within (advance P seen (early++[Action.invoke c o])) g.toFinset at hX
    change e ∈ within (insert z.third L.enrolled) g.toFinset
    simpa [advance_append,hEnr,z] using hX
  have hNewHost : new ⊆ L.host := fun e he => (Finset.mem_filter.mp (hNewAt e he)).1
  have hEnds (e : Edge) (he : e ∈ new) : otherAt z.third e ∈ L.enrolled := by
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp (hNewAt e he)
    have hNe := (fresh_extra_encoded_as_star (hCanon _ (hNewHost he)) (hNewStar e he)).2
    have hAt : otherAt z.third e ∈ insert z.third L.enrolled := by
      unfold otherAt
      split
      · exact h₂
      · exact h₁
    exact (Finset.mem_insert.mp hAt).resolve_left hNe
  have hLabels (i : Fin (firstIntroductions seen (timelineVisits P early)).length) : L.label i < n := by
    have hh := (Finset.mem_filter.mp (L.ordinaryWithin (L.bornEdge_ordinary i false))).1
    obtain h | h := le_total (L.label i) (L.parent i false)
    · have hn := hBound _ hh
      change (edge (L.label i) (L.parent i false)).2 < n at hn
      rw [edge_of_le h] at hn
      exact lt_of_le_of_lt h hn
    · have hn := hBound _ hh
      change (edge (L.label i) (L.parent i false)).2 < n at hn
      rw [edge_comm,edge_of_le h] at hn
      exact hn
  have hzBound : z.third < n := by
    have hH := hHost _ (P.sound c o hCall.1).1
    have hh : edge z.third (z.pivot false) ∈ g.toFinset := by
      apply hH
      rw [← (visit_spec P hCall.1).1]
      exact z.spoke_in_face false
    have HN := hBound _ hh
    rcases le_total z.third (z.pivot false) with h | h
    · rw [edge_of_le h] at HN
      exact lt_of_le_of_lt h HN
    · rw [edge_comm,edge_of_le h] at HN
      exact HN
  let C := cap
  have hOldMarks := L.repairMarks_card offers a hSparse
  have hCaps : (L.repairMarks offers).card+2*new.card+1 ≤ C := by
    have hx : (2*a+12)*L.extra.card ≤ (2*a+12)*q := Nat.mul_le_mul_left _ hJ.le
    have hy : new.card ≤ q := by omega
    dsimp [C,cap]
    nlinarith [Nat.mul_le_mul_left (2*a+12) hJ.le]
  obtain ⟨F,code,hF,hCode⟩ := L.actual_capped_shape_code offers z new p rfl hp hPOrd.le
    hNewStar hNewHost hEnds C hCaps hLabels hzBound hInitial (by
      change 0 < seed.card+L.extra.card
      omega)
  let M := L.repairMarks offers ∪ L.cappedExtraMarks z.third new p
  let G := F.mapNodes L.visibleShapeNode
  let E := L.scaffold (L.retainedBirths M) K ∪ crossingSpokes z
  have hMC : M.card ≤ C := (Finset.card_union_le ..).trans
    ((Nat.add_le_add_left (L.cappedExtraMarks_card z.third new p) _).trans (by simpa [Nat.add_assoc] using hCaps))
  have hBounds := crossing_exact_scaffold P hHost hStep hCanon hSeed hz K hAfter (L.retainedBirths M)
  have hPrefix : early <+: mixedTrace P D Js := ⟨Action.invoke c o::late,hEq.symm⟩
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
      (actual_stopped_mixed_decoded_raw_certificate hinit D seen Js roots hRootSet hRoots hRoot prio
        hPrio hInject hDepth hCanon seed hSeed hEnabled hRootSeed offers hOffer hCap extraMarks
        x job replica hRaw early hPrefix hJT F hF)
  have hCapB := actual_stopped_mixed_retained_birth_count P D seen Js
    (Nat.lt_of_le_of_lt (Nat.zero_le _) fallback.isLt) roots hRootSet hRoots hRoot prio
    (fun _ h => hPrio _ h) hHost hCanon seed hSeed hEnabled hRootSeed offers hOffer D hCap
    early hPrefix ty M Finset.subset_union_left hTy (fun i => hOffer _ (hTyHost i))
  have hB : b ≤ 2*cap*(Js.length*D) :=
    hCapB.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hMC))
  have hLocalM : BannedRealParentPairUpper g os B D d eta (2+2*M.card) := by
    intro row hRow
    apply hLocal row
    intro e he
    exact (hRow e he).trans (by omega)
  have hMass := mixed_pair_certificate_mass_real_parent L M F hF hOrient ty hTy rfl hTyHost
    B D tag replica hd hEta hLocalM
  refine ⟨b,L.extra.card,new.card,code,word,G,M,E,hSize,hJ,hk,hMC,?_,?_,hBounds.1,hB,hCert,hMass.trans ?_⟩
  · rw [hUnion] at hCode
    exact hCode
  · have hCard := hBounds.2
    rw [hK] at hCard
    exact hCard
  · apply div_le_div_of_nonneg_right _ (by positivity)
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

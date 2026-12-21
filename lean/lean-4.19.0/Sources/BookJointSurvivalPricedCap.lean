module

public import BookJointSurvivalPricedNormal
@[expose] public section

/-! The first-extra crossing on an actual canonical book has a finite
capped certificate with no untouched-root requirements. It matches the
same physical host, chronological tape and prefactor conventions as
the completed branch. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog PhysicalInvocation
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.WitnessMass
noncomputable local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 2500000 in
theorem canonical_capped_priced_certificate
    {Root : Type*} {g : Graph} {os : List Offer} {B n : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T)
    (prio : Offer → ℝ) (hPrio : Function.Injective (fun z : OfferType os => prio z.val))
    (D : ℕ) (cs : List (Call Root g os B)) (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hBound : ∀ e ∈ g.toFinset, e.2 < n)
    (hSeed : seed ⊆ within seen g.toFinset) (hSeedPos : 0 < seed.card)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ cs, coversFocus seen (physicalCall c).focus)
    (hRootSeed : ∀ c ∈ cs, (physicalCall c).focus ⊆ seed)
    (hRootParent : ∀ c ∈ cs, (physicalCall c).parent = none)
    (hDistinct : (cs.map Call.root).Nodup)
    (hDepth : ∀ c ∈ cs, D + c.history.back.length ≤ B+1)
    (hRaw : ¬ rawOfferWalkWithin os.toFinset prio D)
    (offers : Finset Offer) (hO : ∀ T ∈ os, T ∈ offers)
    (a : ℕ) (hSparse : ∀ U, (within U seed).card ≤ a*U.card)
    (hInitial : seen.card ≤ 2*seed.card) (q : ℕ) (hq : 0 < q) {d eta : ℝ}
    (hd : 0 < d) (hEta : 0 ≤ eta)
    (hLocal : BannedPrivateUpper g os B D d eta (2+2*((2*a+15)*q))) :
    let P₀ := actualPresentation Root g os B hinit
    let get : Address Root g os B → ℝ := prio ∘ P₀.kind
    let xs := (timedBook get catalog nextCall D 1 cs).1
    (extraSnapshot P₀ seed seen []).card < q →
    q ≤ (extraSnapshot P₀ seed seen xs).card →
    ∃ (b j k : ℕ) (code : CappedShapeCode n seed.card b j k ((2*a+15)*q))
      (G : LabelledPlane PhysicalShapeNode) (M X : Finset Edge),
      j < q ∧ j+k = q ∧ M.card ≤ (2*a+15)*q ∧
      decodeCappedShape seed seen code = some (G,M,X) ∧
      X.card = seed.card+q+2*(b+1) ∧ X ⊆ g.toFinset ∧
      decodedCertificateGood (g := g) (os := os) G ∅ M D B 1 prio ∧
      b ≤ 2*((2*a+15)*q)*D ∧
      (PriorityClockLaw.clockMeasure clockMeasure {x : OfferType os → ℝ |
        decodedCertificateGood (g := g) (os := os) G ∅ M D B 1 (physicalTapeExtend os x)}).toReal ≤
        (1+2*d)^(4*((2*a+15)*q)) *
          ((((2*((2*a+15)*q) : ℕ) : ℝ)*((1+eta)^2*timeBudget d))^b)/(b.factorial : ℝ) := by
  classical
  intro P₀ get xs hStart hFull
  have hNo (c : Call Root g os B) (_ : c ∈ cs) :
      ¬ RawReach (fun o => prio o.2.val) catalog nextCall D c 1 :=
    genuine_rawReach_excluded_by_offer_cap P₀ prio D c 1 hRaw
  let hHost := fun T hT f hf => List.mem_toFinset.mpr
    ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
  let H : Chronology P₀ seen xs := timedBook_safe P₀ get D 1 cs seen hRoots
  obtain ⟨early,late,c,o,K,hEq,hz,hPrev,hBefore,hAfter,hK,hStar,_⟩ :=
    crossing_prefix_and_capped_edges P₀ hHost H hCanon hSeed q hStart hFull
  have hPref : (timedBook (fun o => prio o.2.val) catalog nextCall D 1 cs).1 =
      early++Action.invoke c o::late := hEq
  have hC : Chronology P₀ seen (early++Action.invoke c o::late) := hEq ▸ H
  have hStep : Chronology P₀ seen (early++[Action.invoke c o]) := by
    apply Chronology.prefix (ys := late) P₀
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hC
  let H₀ := hStep.prefix P₀
  let L := H₀.birthLog P₀ hHost hCanon hSeed
  have hEx : extraSnapshot P₀ seed seen early = L.extra := H₀.extraSnapshot_eq P₀ hHost hCanon hSeed
  let z := visit P₀ c o
  let new := K \ L.extra
  have hOldMem : L.extra ⊆ K := hEx ▸ hBefore
  have hUnion : L.extra ∪ new = K := Finset.union_sdiff_of_subset hOldMem
  have hk : L.extra.card+new.card=q := by
    rw [show new.card = K.card-L.extra.card from Finset.card_sdiff_of_subset hOldMem, hK]
    have hh := Finset.card_le_card hOldMem
    omega
  have hJ : L.extra.card < q := hEx ▸ hPrev
  have hEnr : L.enrolled = advance P₀ seen early := H₀.birthLog_enrolled P₀ hHost hCanon hSeed
  let p := edge (z.pivot false) (z.pivot true)
  have hCall := hC.at_invoke P₀
  have hCat := (visit_spec P₀ hCall.1).2
  have hPOrd : z.pivot false < z.pivot true :=
    hCanon _ (List.mem_toFinset.mpr (P₀.focusInHost _ _ hCat))
  have hp : p ∈ within L.enrolled L.host := by
    have hE := hCall.2 _ hCat
    rw [show p = (z.pivot false,z.pivot true) by exact edge_of_le hPOrd.le]
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (P₀.focusInHost _ _ hCat),
      hEnr.symm ▸ hE.1,hEnr.symm ▸ hE.2⟩
  have hNewStar (e : Edge) (he : e ∈ new) : e.1 = z.third ∨ e.2 = z.third :=
    hStar e (hEx.symm ▸ he)
  have hNewAt (e : Edge) (he : e ∈ new) : e ∈ within (insert z.third L.enrolled) L.host := by
    have hX := (Finset.mem_sdiff.mp (hAfter (Finset.mem_sdiff.mp he).1)).1
    change e ∈ within (advance P₀ seen (early++[Action.invoke c o])) g.toFinset at hX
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
  have hLabels (i : Fin (firstIntroductions seen (timelineVisits P₀ early)).length) : L.label i < n := by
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
    have hH := hHost _ (P₀.sound c o hCall.1).1
    have hh : edge z.third (z.pivot false) ∈ g.toFinset := by
      apply hH
      rw [← (visit_spec P₀ hCall.1).1]
      exact z.spoke_in_face false
    have HN := hBound _ hh
    rcases le_total z.third (z.pivot false) with h | h
    · rw [edge_of_le h] at HN
      exact lt_of_le_of_lt h HN
    · rw [edge_comm,edge_of_le h] at HN
      exact HN
  let C := (2*a+15)*q
  have hOldMarks := L.repairMarks_card offers a hSparse
  have hCaps : (L.repairMarks offers).card+2*new.card+1 ≤ C := by
    have hx : (2*a+12)*L.extra.card ≤ (2*a+12)*q := Nat.mul_le_mul_left _ hJ.le
    have hy : new.card ≤ q := by omega
    dsimp [C]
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
  have hBounds := crossing_exact_scaffold P₀ hHost hStep hCanon hSeed hz K hAfter (L.retainedBirths M)
  have ht1 := canonical_decoded_clock_order_extra_marks hinit prio D 1 cs seed seen hCanon hSeed
    hEnabled hRoots hRootSeed hRootParent hPref offers hO (L.cappedExtraMarks z.third new p) F hF
  have ht2 := canonical_actual_capped_checks hinit prio hPrio D 1 cs seed seen hCanon hSeed hEnabled
    hRoots hRootSeed hDistinct hDepth hNo hPref offers hO (L.cappedExtraMarks z.third new p) F hF
  let ty := actualBirthType hinit seen early
  have hTy := canonical_actual_birth_verts hinit hHost H₀ hCanon hSeed
  have hTyHost := actualBirthTypes_host P₀ H₀
  have hOrient := canonical_birthLog_ordered hinit hHost H₀ hCanon hSeed
  have hDepthBound := L.total_retained_under_raw_offer_cap M ty hTy os.toFinset
    (fun i => List.mem_toFinset.mpr (hTyHost i)) prio
    ((L.shapeClockOrder_iff M F hF hOrient ty hTy prio).mp ht1) D hRaw
  have hDB : (L.retainedBirths M).card ≤ 2*C*D :=
    hDepthBound.trans (Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hMC))
  have hBan := L.shapeBan_eq M F hF hOrient ty hTy
  have hRow (e : Edge) (_he : e ∈ g.toFinset) : (incidence G.shapeBan e).card ≤ 2+2*C := by
    rw [hBan]
    have h1 := L.retained_birth_incidence_le M ty hTy e
    have h2 := L.asResourceForest.retained_child_count M e
    have h3 := (L.asResourceForest.chain_count_le_cutpoints M).trans (L.asResourceForest.cutpoints_card_le M)
    change (children (L.asResourceForest.retain M) L.resourceParent e).card ≤ _ at h2
    omega
  have hPair := (hLocal G.shapeBan hRow).2
  have hMass := L.actual_capped_mass_calibrated M C hMC F hF hOrient ty hTy
    (g := g) (os := os) rfl hTyHost B D hd hEta hPair
  refine ⟨(L.retainedBirths M).card,L.extra.card,new.card,code,G,M,E,hJ,hk,hMC,?_ ,?_ ,?_ ,
    ⟨ht1,ht2⟩,hDB,?_⟩
  · rw [hUnion] at hCode
    exact hCode
  · rw [← hK]
    exact hBounds.2
  · exact hBounds.1
  · simpa only [mul_assoc] using hMass

end JSP960.BookJointSurvival.Timeline


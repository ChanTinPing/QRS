module

public import TrueFourCycleActualMixedCappedGeometry
public import BookJointSurvivalSeedRun
public import TrueFourCyclePreplantedDiagnosticSpread
@[expose] public section

/-! Reverse diagnostic geometry on a fixed entire preplanted cone.
A nonrequired old--old edge is paid without an enrollment; otherwise
an actual mixed invocation supplies the first new extra and its
physical ancestry. The program priorities may be the independent
effective occurrences up to that stop. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 2100000 in
theorem projected_mixed_capped_numeric_geometry
    {O Cx : Type*} {g : Graph} {os : List Offer} {n : ℕ}
    (P : Presentation O Cx g os)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset) (D : ℕ)
    (Js : List (MixedJob O Cx ℝ))
    (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hBound : ∀ e ∈ g.toFinset, e.2 < n)
    (hSeed : seed ⊆ within seen g.toFinset) (hSeedPos : 0 < seed.card)
    (hRoots : ∀ J ∈ Js, coversFocus seen (P.data J.root).focus)
    (offers : Finset Offer)
    (a : ℕ) (hSparse : ∀ U, (within U seed).card ≤ a*U.card)
    (hInitial : seen.card ≤ 2*seed.card) (q : ℕ) :
    let xs := mixedTrace P D Js
    (extraSnapshot P seed seen []).card < q →
    q ≤ (extraSnapshot P seed seen xs).card →
    ∃ (b j k : ℕ) (code : CappedShapeCode n seed.card b j k ((2*a+15)*q))
      (G : LabelledPlane PhysicalShapeNode) (M X : Finset Edge),
      j < q ∧ j+k = q ∧ M.card ≤ (2*a+15)*q ∧
      decodeCappedShape seed seen code = some (G,M,X) ∧
      X.card = seed.card+q+2*(b+1) ∧ X ⊆ g.toFinset := by
  classical
  intro xs hStart hFull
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
  let C := (2*a+15)*q
  have hOldMarks := L.repairMarks_card offers a hSparse
  have hCaps : (L.repairMarks offers).card+2*new.card+1 ≤ C := by
    have hx : (2*a+12)*L.extra.card ≤ (2*a+12)*q := Nat.mul_le_mul_left _ hJ.le
    have hy : new.card ≤ q := by omega
    dsimp [C]
    nlinarith [Nat.mul_le_mul_left (2*a+12) hJ.le]
  obtain ⟨F,code,_hF,hCode⟩ := L.actual_capped_shape_code offers z new p rfl hp hPOrd.le
    hNewStar hNewHost hEnds C hCaps hLabels hzBound hInitial (by
      change 0 < seed.card+L.extra.card
      omega)
  let M := L.repairMarks offers ∪ L.cappedExtraMarks z.third new p
  let G := F.mapNodes L.visibleShapeNode
  let E := L.scaffold (L.retainedBirths M) K ∪ crossingSpokes z
  have hMC : M.card ≤ C := (Finset.card_union_le ..).trans
    ((Nat.add_le_add_left (L.cappedExtraMarks_card z.third new p) _).trans (by simpa [Nat.add_assoc] using hCaps))
  have hBounds := crossing_exact_scaffold P hHost hStep hCanon hSeed hz K hAfter (L.retainedBirths M)
  refine ⟨(L.retainedBirths M).card,L.extra.card,new.card,code,G,M,E,hJ,hk,hMC,?_,?_,hBounds.1⟩
  · rw [hUnion] at hCode
    exact hCode
  · calc
      E.card = seed.card + K.card + 2 * ((L.retainedBirths M).card + 1) := hBounds.2
      _ = _ := by rw [hK]


private theorem within_edge_endpoints {U : Finset ℕ} {E : Finset Edge} {x y : ℕ}
    (h : edge x y ∈ within U E) : x ∈ U ∧ y ∈ U := by
  rcases le_total x y with hxy|hyx
  · rw [edge_of_le hxy] at h
    exact (Finset.mem_filter.mp h).2
  · rw [edge_comm,edge_of_le hyx] at h
    exact ⟨(Finset.mem_filter.mp h).2.2,(Finset.mem_filter.mp h).2.1⟩

theorem preplanted_cone_sparse {L : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ) (U : Finset ℕ) :
    (within U (conePathCore v xs)).card ≤ 3*U.card := by
  classical
  by_cases hU : U = ∅
  · simp [hU,within]
  · have hCardU : 1 ≤ U.card := by
      exact Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hU)
    let J := (Finset.univ : Finset (Fin L)).filter (fun i => xs i.castSucc ∈ U)
    let R := J.image (fun i => edge (xs i.castSucc) (xs i.succ))
    have hR : R.card ≤ U.card := Finset.card_image_le.trans (Finset.card_le_card_of_injOn
      (fun i => xs i.castSucc)
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun i _ j _ he => Fin.ext (congrArg (fun j : Fin (L+1) => j.val) (xs.injective he))))
    have hs : within U (conePathCore v xs) ⊆
        insert (conePathClosure xs) (U.image (edge v) ∪ R) := by
      intro e he
      have heH := (Finset.mem_filter.mp he).1
      unfold conePathCore at heH
      rcases Finset.mem_insert.mp heH with rfl|heH
      · exact Finset.mem_insert_self _ _
      rcases Finset.mem_union.mp heH with hSp|hRim
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hSp
        apply Finset.mem_insert_of_mem
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨xs i,(within_edge_endpoints he).2,rfl⟩)
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hRim
        apply Finset.mem_insert_of_mem
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(within_edge_endpoints he).1⟩,rfl⟩)
    have hBound := Finset.card_le_card hs
    have hInsert := Finset.card_insert_le (conePathClosure xs) (U.image (edge v) ∪ R)
    have hUnion := Finset.card_union_le (U.image (edge v)) R
    have hSpoke : (U.image (edge v)).card ≤ U.card := Finset.card_image_le
    omega

theorem preplanted_path_first_geometric_diagnostic
    {O Cx : Type*} {g : Graph} {os : List Offer} {n : ℕ}
    (P : Presentation O Cx g os) (hOffers : ∀ T ∈ os, faceEdges T ⊆ g.toFinset) (D : ℕ)
    (jobs : List (MixedJob O Cx ℝ))
    {L : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ)
    (hDistinct : ∀ i, v ≠ xs i) (hLength : 2 ≤ L)
    (hHost : conePathCore v xs ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hBound : ∀ e ∈ g.toFinset, e.2 < n)
    (hRoots : ∀ J ∈ jobs, (P.data J.root).focus ⊆ conePathCore v xs)
    (offers : Finset Offer) :
    let seed := conePathCore v xs
    let seen := extraSupport seed
    1 ≤ (extraSnapshot P seed seen (mixedTrace P D jobs)).card →
      (∃ f ∈ within seen g.toFinset, f ∉ seed ∧
        (insert f seed).card = 3+2*(L-1)+2) ∨
      ∃ (b : ℕ) (code : CappedShapeCode n seed.card b 0 1 21)
        (G : LabelledPlane PhysicalShapeNode) (M X : Finset Edge),
        M.card ≤ 21 ∧ decodeCappedShape seed seen code = some (G,M,X) ∧
        X.card = 3+2*(L-1+(b+1))+2 ∧ X ⊆ g.toFinset := by
  classical
  intro seed seen hStep
  have hs : seed.card = 3+(2*(L-1)+1) := conePathCore_card v xs hDistinct hLength
  have hk : seed ⊆ within seen g.toFinset := seed_within hHost
  by_cases hEarly : (extraSnapshot P seed seen []).card < 1
  · have hCover : ∀ J ∈ jobs, coversFocus seen (P.data J.root).focus := by
      intro J hJ e he
      exact (Finset.mem_filter.mp (hk (hRoots J hJ he))).2
    obtain ⟨b,j,k,code,G,M,X,hj,hjk,hM,hDecode,hCard,hLive⟩ :=
      projected_mixed_capped_numeric_geometry P hOffers D jobs seed seen hCanon hBound hk
        (by omega) hCover offers 3 (preplanted_cone_sparse v xs)
        (extraSupport_card_le seed) 1 hEarly hStep
    have hj0 : j = 0 := by omega
    have hk1 : k = 1 := by omega
    subst j
    subst k
    exact Or.inr ⟨b,code,G,M,X,hM,hDecode,by omega,hLive⟩
  · have hNon : (extraSnapshot P seed seen []).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨f,hf⟩ := hNon
    have hF : f ∈ within seen g.toFinset \ seed := by
      have hh := (Finset.mem_sdiff.mp hf)
      exact Finset.mem_sdiff.mpr ⟨by simpa [advance] using hh.1,
        fun hM => hh.2 (Finset.mem_union_left _ hM)⟩
    obtain ⟨hfH,hfN⟩ := Finset.mem_sdiff.mp hF
    exact Or.inl ⟨f,hfH,hfN,by rw [Finset.card_insert_of_notMem hfN]; omega⟩

end
end JSP960.TrueFourCycle

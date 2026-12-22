module

-- Source only. Both untagged coarse endpoint rows of literal genuine native cells.
public import TrueFourCycleAdjacentOpenCoarseWordRows
public import TrueFourCycleEffectivePhysicalLinkRows
public import TrueFourCycleAdjacentOpenLiteralCoarseCell
public import TrueFourCycleAdjacentOpenHomogeneousFactorialBill
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open scoped Classical Topology BigOperators
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _
local instance (n L v a c : ℕ) : Fintype (ValidAnchoredInitialLink n L v a c) := Fintype.ofFinite _

abbrev AdjacentNativeOpenRowWords {n : ℕ} (G : Graph) (L : ℕ) (v e : Fin n) (rev : Bool) :=
  Σ w : {w : AdjacentWedgeKey n // w.v=v ∧ (if rev then w.c else w.a)=e ∧
      edge w.a.val w.c.val∉G.toFinset},
    {x : ValidAnchoredInitialLink n L w.val.v.val w.val.a.val w.val.c.val //
      adjacentLiteralOpenCellLive G w.val.v.val x.val.val}

private theorem adjacent_native_open_row_words_bare
    {n L : ℕ} (G : Graph) (v e : Fin n) (rev : Bool) (h : v.val∈graphEndpoints G)
    (u : effectivePhysicalSpoke G ⟨v.val,h⟩) (hU : u.val.val=edge v.val e.val)
    {D B : ℝ} (hD : 0<D) (hB : 0≤B)
    (hRow : ∀ p,∑ q,effectivePhysicalLink G ⟨v.val,h⟩ D p q≤2)
    (f : AdjacentNativeOpenRowWords G L v e rev→ℝ)
    (hF : ∀ j,|f j|≤B*(D⁻¹)^L) :
    (∑ j,|f j|)≤B*2^L := by
  let J := AdjacentNativeOpenRowWords G L v e rev
  let a : GraphVertex G := ⟨v.val,h⟩
  let A := effectivePhysicalLink G a D
  let x (j : J) : AdjacentOpenRealLabels G a.val L := by
    have hv : j.1.val.v=v := j.1.property.1
    refine ⟨j.2.val.val.val,?_,j.2.property.2.1⟩
    intro i
    exact (congrArg (fun b : Fin n=>coneSpoke b.val j.2.val.val.val i∈G.toFinset) hv).mp (j.2.property.1 i)
  let p (j : J) := adjacentOpenLabelsToWord G a L hD.ne' (x j)
  have hVert (j : J) (i : Fin (L+1)) : offEndpoint a.val ((p j).val i).val.val =
      j.2.val.val.val i :=
    adjacent_open_labels_embedding_offendpoint G a L (x j) i
  let path (j : J) : Fin (L+1)→effectivePhysicalSpoke G a := (p j).val
  have hPath : Function.Injective path := by
    intro j k hjk
    have hLabels : j.2.val.val.val=k.2.val.val.val := by
      apply Function.Embedding.ext
      intro i
      exact (hVert j i).symm.trans
        ((congrArg (fun z : effectivePhysicalSpoke G a=>offEndpoint a.val z.val.val)
          (congrFun hjk i)).trans (hVert k i))
    have hv : j.1.val.v=k.1.val.v := j.1.property.1.trans k.1.property.1.symm
    have ha : j.1.val.a=k.1.val.a := by
      apply Fin.ext
      exact j.2.val.val.property.1.symm.trans
        ((congrArg (fun z : Fin (L+1)↪ℕ=>z 0) hLabels).trans k.2.val.val.property.1)
    have hc : j.1.val.c=k.1.val.c := by
      apply Fin.ext
      exact j.2.val.val.property.2.1.symm.trans
        ((congrArg (fun z : Fin (L+1)↪ℕ=>z (Fin.last L)) hLabels).trans k.2.val.val.property.2.1)
    have hW : j.1=k.1 := by
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext hv (Prod.ext ha hc)
    apply Sigma.ext hW
    rcases j with ⟨jw,jx⟩
    rcases k with ⟨kw,kx⟩
    dsimp only at hW hLabels ⊢
    subst kw
    exact heq_of_eq (Subtype.ext (Subtype.ext (Subtype.ext hLabels)))
  have hA (i j : effectivePhysicalSpoke G a) : 0≤A i j :=
    effective_physical_link_nonneg G a hD.le i j
  have hS (i j : effectivePhysicalSpoke G a) : A i j=A j i :=
    effective_physical_link_symmetric G a D i j
  have hStep (j : J) (i : Fin L) : A (path j i.castSucc) (path j i.succ)=D⁻¹ := by
    have hNZ := (p j).property i
    change A (path j i.castSucc) (path j i.succ)≠0 at hNZ
    unfold A effectivePhysicalLink at hNZ ⊢
    split at hNZ
    · rename_i hPos
      rw [ite_eq_left hPos]
    · exact False.elim (hNZ rfl)
  have hPort (j : J) (i : Fin (L+1)) (hi : j.2.val.val.val i=e.val) : path j i=u := by
    apply Subtype.ext
    apply Subtype.ext
    change edge v.val (j.2.val.val.val i)=u.val.val
    rw [hi,hU]
  cases rev
  · apply adjacent_open_coarse_fixed_word_row L A u path hPath _ hB hD.ne' hA hRow hStep f hF
    intro j
    apply hPort
    exact j.2.val.val.property.1.trans (congrArg Fin.val j.1.property.2.1)
  · apply adjacent_open_coarse_last_word_row L A u path hPath _ hB hD.ne' hA hRow hS hStep f hF
    intro j
    apply hPort
    exact j.2.val.val.property.2.1.trans (congrArg Fin.val j.1.property.2.1)

set_option maxHeartbeats 6000000 in
theorem eventually_adjacent_open_literal_coarse_fixed_orientation :
    ∀ᶠ n : ℕ in atTop,∀ (L : ℕ) (v e : Fin n) (rev : Bool)
      (hist : PrefixTrace (lowerCommonSteps n)),
      let G := host (physicalCompleteGraph n) hist
      let D := lowerCommonD n
      let U := Real.log (1+2*D)/2
      let Q := effectiveProxySafeProfile D 1
      ∀ (hv : v.val∈graphEndpoints G) (u : effectivePhysicalSpoke G ⟨v.val,hv⟩),
      u.val.val=edge v.val e.val →
      (∀ p,∑ q,effectivePhysicalLink G ⟨v.val,hv⟩ D p q≤2) →
      2≤L → 4*L≤nativeTerminalDepth n → 0<D →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) hist →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) G →
      (∑ j : AdjacentNativeOpenRowWords G L v e rev,
        |nativeOpenWedgeCanonicalEffectiveCell n j.1.val.triangle j.1.val.v.val j.2.val.val.val
          j.1.val.roots (fun _=>1) hist|)≤
        (12/Q)*((512*U)^L/(L.factorial:ℝ)) := by
  filter_upwards [eventually_adjacent_open_literal_coarse_cell] with n hCell
  intro L v e rev hist G D U Q hv u hu hRow hL hCap hD hGood hNative
  let J := AdjacentNativeOpenRowWords G L v e rev
  let f (j : J) := nativeOpenWedgeCanonicalEffectiveCell n j.1.val.triangle j.1.val.v.val
    j.2.val.val.val j.1.val.roots (fun _=>1) hist
  let B := (12/Q)*((256*U)^L/(L.factorial:ℝ))
  have hQ : 0<Q := by unfold Q effectiveProxySafeProfile effectiveLinkPhysicalProfile; positivity
  have hU : 0≤U := by unfold U; exact div_nonneg (Real.log_nonneg (by nlinarith only [hD.le])) (by norm_num)
  have hB : 0≤B := by unfold B; positivity
  have hMass : paidWindowMass D 1=U/D := by
    unfold paidWindowMass U
    rw [mul_one]
    ring
  have hf (j : J) : |f j|≤B*(D⁻¹)^L := by
    have h := hCell L j.1.val hist j.2.val hL hCap hD hGood hNative j.1.property.2.2 j.2.property
    dsimp only at h
    refine (h.trans (adjacent_open_native_homogeneous_factorial_bill L hD 1 1)).trans_eq ?_
    change (12/Q)*(256*paidWindowMass D 1)^L/(L.factorial:ℝ)=_
    rw [hMass,←mul_div_assoc,div_pow]
    unfold B
    rw [div_eq_mul_inv _ (D^L),←inv_pow]
    ring
  refine (adjacent_native_open_row_words_bare G v e rev hv u hu hD hB hRow f hf).trans_eq ?_
  unfold B
  rw [show (512*U)^L=(256*U)^L*(2:ℝ)^L by rw [←mul_pow]; congr 1; ring]
  ring

#print axioms eventually_adjacent_open_literal_coarse_fixed_orientation
end
end JSP960.TrueFourCycle

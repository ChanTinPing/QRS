module

public import TrueFourCycleThinPositiveFreshPrice
public import TrueFourCycleThinSelectorRawFields
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_thin_selected_fresh_short_monotone
    (N d l r k M M' : ℕ) (G : Graph) (base : Offer)
    (z : {z // z∈degreeGateNativeMarkedSector N d l r k G})
    (hM : M ≤ M')
    (hTag : offNativeSelectedMarkedSector N d l r k M G base z=.returnShort) :
    offNativeSelectedMarkedSector N d l r k M' G base z=.returnShort := by
  unfold offNativeSelectedMarkedSector OffNativeOrderedMarkLift.sector
    offOriginalMarkedSector offNativeExposureSector at hTag ⊢
  obtain ⟨hNested,hShare,hEqual,hLoss,hFresh,hLen⟩ :=
    (off_first_return_short_iff _ _ _ _ _ _ _).mp hTag
  exact (off_first_return_short_iff _ _ _ _ _ _ _).mpr
    ⟨hNested,hShare,hEqual,hLoss,hFresh,hLen.trans_le hM⟩

/-- The opaque short selector is used with an enlarged classification
aperture only. This connects each actually retained root cell to the
existing exact local fresh atlas for either exit choice. -/
theorem off_thin_positive_fresh_root_to_actual_selector
    (N d J k a b : ℕ) (G : Graph) (base : Offer) (e : Edge)
    (hLen : k+1+a+b≤J) (z : DegreeGateHostMarkedObject)
    (hz : z∈offThinPositiveFreshRootRoster N d J G base e (k,a,b)) :
    z.1=e ∧ ∃ shared : Bool,z∈offShortActualFreshSelected N d k a b J 0 G base shared := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨hRoot,hTag⟩ := (Finset.mem_filter.mp hu).2
  have hTag' := off_thin_selected_fresh_short_monotone N d (k+1+a) (k+1+b) (k+1)
    (J+1) (2*J+1) G base u (by omega) hTag
  have hCut : k+1+a+b≤offShortReleaseCutoff J N := by
    unfold offShortReleaseCutoff
    omega
  let s := decide ((u.val.2.1.1[k]?).map Prod.snd=(u.val.2.1.2[k]?).map Prod.snd)
  refine ⟨hRoot,s,?_⟩
  exact Finset.mem_map.mpr ⟨u,
    Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,Nat.zero_le _,by omega,by omega,hCut,hTag',rfl⟩,rfl⟩

/-- Every literal marked element reads back into the actual same-host
rim tape. The comparison controls both coincident starts and distinct
starts and requires only the actual native length cutoff. -/
theorem off_thin_positive_fresh_root_readback
    (N d J k a b : ℕ) (G : Graph) (base : Offer) (e : Edge)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) (hLen : k+1+a+b≤J)
    (hLong : 0<a+b) (z : DegreeGateHostMarkedObject)
    (hz : z∈offThinPositiveFreshRootRoster N d J G base e (k,a,b)) :
    ∃ (D : OffShortRawParts) (x s t y : ℕ) (U V I : List ℕ),
      let PL := D.earlier++[(D.terminal,D.leftStart)]
      let PR := D.earlier++[(D.terminal,D.rightStart)]
      let F := offNativePairFootprint e PL PR
      D.earlier.length=k ∧ PL++D.left=z.2.1.1 ∧ PR++D.right=z.2.1.2 ∧
      U.length=a ∧ V.length=b ∧
      OffShortAliasRimTrace x s U D.left ∧ OffShortAliasRimTrace x t V D.right ∧
      (s::U).getLast?=some y ∧ (t::V).getLast?=some y ∧
      degreeGateWordEnd e PL=edge x s ∧ degreeGateWordEnd e PR=edge x t ∧
      (s::U).dropLast++(t::V).reverse=(s::I)++[t] ∧ I.length+1=a+b ∧ F.card=3+k ∧
      let A := (s::I)++[t]
      A.IsChain (OffThinPhysicalLink G x) ∧
      (∀ (i j : ℕ) (hi : i<A.length) (hj : j<A.length), i<j →
        ¬(i=0 ∧ j=I.length+1) → A[i]≠A[j]) ∧
      (∀ (j : ℕ) (hj : j<A.length), 0<j → j<I.length+1 → A[j]∉F) := by
  obtain ⟨hRoot,shared,hSelected⟩ :=
    off_thin_positive_fresh_root_to_actual_selector N d J k a b G base e hLen z hz
  rw [←hRoot]
  exact off_thin_positive_native_selector_read_tape N d k a b J 0 G base shared hSort z hLong
    (Or.inr hSelected)

private theorem off_thin_positive_fresh_filter_word
    (N d J : ℕ) (G : Graph) (base : Offer) (e : Edge) (w : OffThinForkLayout)
    (P : DegreeGateWord × DegreeGateWord) :
    (offThinPositiveFreshRootRoster N d J G base e w).filter (fun z=>z.2.1=P) =
      offThinNativeFreshWordFibre N d (w.1+1+w.2.1) (w.1+1+w.2.2) (w.1+1) (J+1)
        G base e P.1 P.2 := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz,hPair⟩ := Finset.mem_filter.mp hz
    obtain ⟨g,hg,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hRoot,hTag⟩ := (Finset.mem_filter.mp hg).2
    have h : g.val=(e,(P.1,P.2),g.val.2.2) := by
      apply Prod.ext hRoot
      exact Prod.ext hPair rfl
    exact Finset.mem_map.mpr ⟨g,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,h,hTag⟩,rfl⟩
  · intro hz
    obtain ⟨g,hg,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hParts,hTag⟩ := (Finset.mem_filter.mp hg).2
    refine Finset.mem_filter.mpr ⟨?_,congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1) hParts⟩
    exact Finset.mem_map.mpr ⟨g,Finset.mem_filter.mpr
      ⟨Finset.mem_attach _ _,congrArg Prod.fst hParts,hTag⟩,rfl⟩

/-- Disjoint exact fibre decomposition. Every original mark retains
its original root, ordered words, marked offer, and coefficient. -/
theorem off_thin_positive_fresh_root_sum_word_fibres {Γ : Type*} [AddCommMonoid Γ]
    (N d J : ℕ) (G : Graph) (base : Offer) (e : Edge) (w : OffThinForkLayout)
    (f : DegreeGateHostMarkedObject→Γ) :
    let A := offThinPositiveFreshRootRoster N d J G base e w
    let W := A.image (fun z=>z.2.1)
    (∑ z∈A,f z)=∑ P∈W,∑ z∈offThinNativeFreshWordFibre N d
      (w.1+1+w.2.1) (w.1+1+w.2.2) (w.1+1) (J+1) G base e P.1 P.2,f z := by
  intro A W
  have hMaps (z : DegreeGateHostMarkedObject) (hz : z∈A) : z.2.1∈W :=
    Finset.mem_image_of_mem (fun x : DegreeGateHostMarkedObject=>x.2.1) hz
  calc
    _ = ∑ P∈W,∑ z∈A.filter (fun z=>z.2.1=P),f z :=
      (Finset.sum_fiberwise_of_maps_to (g:=fun x : DegreeGateHostMarkedObject=>x.2.1) hMaps f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro P _
      have h := off_thin_positive_fresh_filter_word N d J G base e w P
      change A.filter (fun z=>z.2.1=P) = _ at h
      rw [h]

theorem off_thin_positive_fresh_root_card_word_fibres
    (N d J : ℕ) (G : Graph) (base : Offer) (e : Edge) (w : OffThinForkLayout) :
    let A := offThinPositiveFreshRootRoster N d J G base e w
    let W := A.image (fun z=>z.2.1)
    A.card=∑ P∈W,(offThinNativeFreshWordFibre N d
      (w.1+1+w.2.1) (w.1+1+w.2.2) (w.1+1) (J+1) G base e P.1 P.2).card := by
  intro A W
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using!
    off_thin_positive_fresh_root_sum_word_fibres N d J G base e w (fun _=>(1:ℕ))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

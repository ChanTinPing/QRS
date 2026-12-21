module

public import TrueFourCycleThinOriginalOrientation
public import TrueFourCycleThinLiteralFreshFibre
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private theorem off_thin_painted_focus_of_label_pair (φ : ℕ→ℕ) (e f : Edge)
    (h : (offExposeEndpoints e).image φ=(offExposeEndpoints f).image φ) :
    degreeGatePaintEdge φ e=degreeGatePaintEdge φ f := by
  simp only [offExposeEndpoints,Finset.image_insert,Finset.image_singleton] at h
  have h₁ : φ e.1∈({φ f.1,φ f.2}:Finset ℕ) := h ▸ (by simp)
  have h₂ : φ e.2∈({φ f.1,φ f.2}:Finset ℕ) := h ▸ (by simp)
  have h₃ : φ f.1∈({φ e.1,φ e.2}:Finset ℕ) := h.symm ▸ (by simp)
  have h₄ : φ f.2∈({φ e.1,φ e.2}:Finset ℕ) := h.symm ▸ (by simp)
  simp only [Finset.mem_insert,Finset.mem_singleton] at h₁ h₂ h₃ h₄
  apply Prod.ext
  · change min (φ e.1) (φ e.2)=min (φ f.1) (φ f.2)
    omega
  · change max (φ e.1) (φ e.2)=max (φ f.1) (φ f.2)
    omega

private theorem off_thin_original_equal_focus_tag_reverse
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (t u : Offer) (ht : t∈C.roster) (hu : u∈C.roster) (τ : Offer) (k J : ℕ)
    (h : (offExposeEndpoints (degreeGateBirthParent t)).image C.φ=
      (offExposeEndpoints (degreeGateBirthParent u)).image C.φ) :
    offOriginalMarkedSector C hs t u ht hu
      (degreeGateThird (degreeGatePaintEdge C.φ (degreeGateBirthParent t)) τ) k J=
    offOriginalMarkedSector C hs u t hu ht
      (degreeGateThird (degreeGatePaintEdge C.φ (degreeGateBirthParent u)) τ) k J := by
  have hTip : degreeGateThird (degreeGatePaintEdge C.φ (degreeGateBirthParent t)) τ =
      degreeGateThird (degreeGatePaintEdge C.φ (degreeGateBirthParent u)) τ :=
    congrArg (fun f=>degreeGateThird f τ) (off_thin_painted_focus_of_label_pair C.φ _ _ h)
  unfold offOriginalMarkedSector offNativeExposureSector
  dsimp only
  have hNested : offNativeNested C hs t u ht hu=offNativeNested C hs u t hu ht := by
    simp [offNativeNested,or_comm]
  rw [hNested,hTip]
  simp only [h,eq_self,decide_true]
  rw [Finset.inter_comm (offExposeEndpoints (degreeGateBirthParent t)),
    Finset.union_comm
      ((degreeGateAncestralBirths C hs (degreeGateBirthParent t) (C.live t ht).1).toFinset),
    Nat.add_comm
      ((degreeGateAncestralBirths C hs (degreeGateBirthParent t) (C.live t ht).1).length-k)]

/-- Reversing the literal words reverses their unique typed lifts.
The equality of the painted focuses binds the same marked third
label, including the old-tip choice. -/
theorem off_thin_native_selected_equal_focus_reverse
    (N d l r k J : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (hz : z∈degreeGateNativeMarkedSector N d l r k G)
    (hTag : let S := offNativeSelectedMarkedSector N d l r k J G base ⟨z,hz⟩
      S=.returnOld ∨ S=.returnShort ∨ S=.returnLong) :
    offNativeSelectedMarkedSector N d r l k J G base
      ⟨offNativeSwapMarks z,off_native_swap_cell_mem N d l r k G z hz⟩=
        offNativeSelectedMarkedSector N d l r k J G base ⟨z,hz⟩ := by
  let T := liveProposals (physicalCompleteOffers N) G
  let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  have hGen
      (A : OffNativeOrderedMarkLift T d base z)
      (B : OffNativeOrderedMarkLift T d base (offNativeSwapMarks z))
      (hTag' : A.sector A.third k J=.returnOld ∨ A.sector A.third k J=.returnShort ∨
        A.sector A.third k J=.returnLong) :
      B.sector B.third k J=A.sector A.third k J := by
    rcases A with ⟨t,u,ht,hu,hNe,hL,hR⟩
    rcases B with ⟨t',u',ht',hu',hNe',hL',hR'⟩
    have htEq : t'=u := degree_gate_offer_address_injective C hs t' u ht' hu (hL'.trans hR.symm)
    have huEq : u'=t := degree_gate_offer_address_injective C hs u' t hu' ht (hR'.trans hL.symm)
    subst t'; subst u'
    have hEqual : (offExposeEndpoints (degreeGateBirthParent t)).image C.φ=
        (offExposeEndpoints (degreeGateBirthParent u)).image C.φ := by
      unfold OffNativeOrderedMarkLift.sector offOriginalMarkedSector offNativeExposureSector at hTag'
      dsimp only at hTag'
      rcases hTag' with hOld|hShort|hLong
      · exact of_decide_eq_true ((off_second_return_old_iff _ _ _ _ _ _ _).mp hOld).2.2.1
      · exact of_decide_eq_true ((off_first_return_short_iff _ _ _ _ _ _ _).mp hShort).2.2.1
      · exact of_decide_eq_true ((off_first_return_long_iff _ _ _ _ _ _ _).mp hLong).2.2.1
    exact (off_thin_original_equal_focus_tag_reverse C hs t u ht hu z.2.2 k J hEqual).symm
  exact hGen
    (offNativeSelectedMarkLift N d l r k G base z hz)
    (offNativeSelectedMarkLift N d r l k G base (offNativeSwapMarks z)
      (off_native_swap_cell_mem N d l r k G z hz)) hTag

/-- The rectangle and positive triangular retained cutoff are both
preserved when the native ordered pair is reversed. -/
theorem off_thin_positive_fresh_root_swap
    (N d J k a b : ℕ) (G : Graph) (base : Offer) (e : Edge)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈offThinPositiveFreshRootRoster N d J G base e (k,a,b)) :
    offNativeSwapMarks z∈offThinPositiveFreshRootRoster N d J G base e (k,b,a) := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨hRoot,hTag⟩ := (Finset.mem_filter.mp hx).2
  have hZ := off_native_swap_cell_mem N d (k+1+a) (k+1+b) (k+1) G x.val x.property
  have hTag' := off_thin_native_selected_equal_focus_reverse N d (k+1+a) (k+1+b) (k+1)
    (J+1) G base x.val x.property (Or.inr (Or.inl hTag))
  exact Finset.mem_map.mpr ⟨⟨offNativeSwapMarks x.val,hZ⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hRoot,hTag'.trans hTag⟩,rfl⟩

/-- The actual root-and-offer sector with a positive common history,
a long arm in the true rectangular test, and a fresh sole alias. -/
def offThinPositiveFreshOriginalAtType (N d J L : ℕ) (G : Graph) (base : Offer)
    (e : Edge) (τ : Offer) : Finset DegreeGateHostMarkedObject :=
  ((offThinForkLongRetained J L).biUnion (offThinPositiveFreshRootRoster N d J G base e)).filter
    (fun z=>z.2.2=τ)

theorem off_thin_positive_fresh_original_type_exact
    (N d J L : ℕ) (G : Graph) (base : Offer) (e : Edge) (τ : Offer) (b : ℝ) :
    let A := offThinPositiveFreshOriginalAtType N d J L G base e τ
    (∑ z∈A,degreeGateNativeMarkedCoefficient N d G 1 b z)=
      2*(∑ z∈(longInjectiveOriginalRootMarkBank N d G e τ).filter (fun z=>z∈A),
        degreeGateNativeMarkedCoefficient N d G 1 b z) := by
  intro A
  apply off_thin_native_ordered_group_two_mul N d G e τ A
  · intro z hz
    obtain ⟨hZ,hT⟩ := Finset.mem_filter.mp hz
    obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp hZ
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hw
    exact ⟨(Finset.mem_filter.mp hx).2.1,hT⟩
  · intro z hz
    obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hz).1
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hw
    exact ⟨w.1+1+w.2.1,w.1+1+w.2.2,w.1+1,x.property⟩
  · intro z hz
    obtain ⟨hZ,hT⟩ := Finset.mem_filter.mp hz
    obtain ⟨⟨k,a,b⟩,hR,hw⟩ := Finset.mem_biUnion.mp hZ
    have hKeep := (off_thin_fork_long_retained_mem J L (k,a,b)).mp hR
    have hR' : (k,b,a)∈offThinForkLongRetained J L := by
      apply (off_thin_fork_long_retained_mem J L (k,b,a)).mpr
      exact ⟨by simpa [offThinForkTotal,Nat.add_right_comm] using hKeep.1,hKeep.2.symm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨(k,b,a),hR',off_thin_positive_fresh_root_swap N d J k a b G base e z hw⟩,hT⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

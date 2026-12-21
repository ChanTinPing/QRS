module

public import TrueFourCycleLongInjectiveFullZeroBank
public import TrueFourCycleIndependentOffShortActualOrientationFactor
public import TrueFourCycleIndependentOffNativeSwapCells
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Native orientation even when the common history is empty or the
positive chart has gone past a retained aperture. -/
theorem off_thin_original_orientation_disjoint
    (N d : ℕ) (G : Graph) (e : Edge) (τ : Offer)
    (z : DegreeGateHostMarkedObject) (hz : z∈longInjectiveOriginalRootMarkBank N d G e τ) :
    offNativeSwapMarks z∉longInjectiveOriginalRootMarkBank N d G e τ := by
  intro hSwap
  let L := (degreeGatePhysicalTauRoster N d G e τ).toList
  have hL : L.Nodup := Finset.nodup_toList _
  obtain ⟨x,hx,hxZ⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  obtain ⟨y,hy,hyZ⟩ := List.mem_map.mp (List.mem_toFinset.mp hSwap)
  have hx' : x∈degreeGateTwoMarks L := hx
  have hy' : y∈degreeGateTwoMarks L := hy
  have hX := degree_gate_two_marks_roster L hL x.1 x.2.1 x.2.2 hx'
  have hY := degree_gate_two_marks_roster L hL y.1 y.2.1 y.2.2 hy'
  have hX₁ := (Finset.mem_filter.mp (Finset.mem_toList.mp hX.1)).2
  have hX₂ := (Finset.mem_filter.mp (Finset.mem_toList.mp hX.2.1)).2
  have hY₁ := (Finset.mem_filter.mp (Finset.mem_toList.mp hY.1)).2
  have hY₂ := (Finset.mem_filter.mp (Finset.mem_toList.mp hY.2.1)).2
  have hWords := hyZ.trans (congrArg offNativeSwapMarks hxZ).symm
  have hM : y.1=x.2.1 := Subtype.ext (Prod.ext
    (congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hWords)
    (hY₁.trans hX₂.symm))
  have hN : y.2.1=x.1 := Subtype.ext (Prod.ext
    (congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hWords)
    (hY₂.trans hX₁.symm))
  exact off_true_two_marks_not_reverse L hL x.1 x.2.1 x.2.2 y.2.2 hx'
    (by rw [←hM,←hN]; exact hy')

private theorem off_thin_original_orientation_exists
    (N d : ℕ) (G : Graph) (e : Edge) (τ : Offer) (W V : DegreeGateWord)
    (hW : (W,τ)∈degreeGateDirectRoster (liveProposals (physicalCompleteOffers N) G) d e none)
    (hV : (V,τ)∈degreeGateDirectRoster (liveProposals (physicalCompleteOffers N) G) d e none)
    (hNe : W≠V) :
    (e,(W,V),τ)∈longInjectiveOriginalRootMarkBank N d G e τ ∨
      (e,(V,W),τ)∈longInjectiveOriginalRootMarkBank N d G e τ := by
  let T := liveProposals (physicalCompleteOffers N) G
  let m : ↥(degreeGateDirectRoster T d e none) := ⟨(W,τ),hW⟩
  let n : ↥(degreeGateDirectRoster T d e none) := ⟨(V,τ),hV⟩
  let L := (degreeGatePhysicalTauRoster N d G e τ).toList
  have hmL : m∈L := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
  have hnL : n∈L := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
  have hMN : m≠n := fun eq=>hNe (congrArg (fun x=>x.val.1) eq)
  rcases off_true_two_marks_orientation_exists L m n hmL hnL hMN with ⟨A,hA⟩|⟨A,hA⟩
  · exact Or.inl (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(m,n,A),hA,rfl⟩))
  · exact Or.inr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(n,m,A),hA,rfl⟩))

theorem off_thin_native_cell_original_orientation
    (N d l r k : ℕ) (G : Graph) (z : DegreeGateHostMarkedObject)
    (hz : z∈degreeGateNativeMarkedSector N d l r k G) :
    z∈longInjectiveOriginalRootMarkBank N d G z.1 z.2.2 ∨
      offNativeSwapMarks z∈longInjectiveOriginalRootMarkBank N d G z.1 z.2.2 := by
  obtain ⟨e,_,hE⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨⟨m,n⟩,hmn,rfl⟩ := Finset.mem_image.mp hE
  obtain ⟨hP,hNe,hType,_,_,_⟩ := Finset.mem_filter.mp hmn
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp hP
  have hWord : m.1≠n.1 := fun h=>hNe (Prod.ext h hType)
  have hn' : (n.1,m.2)∈degreeGateDirectRoster (liveProposals (physicalCompleteOffers N) G) d e none := by
    rwa [hType,Prod.eta]
  exact off_thin_original_orientation_exists N d G e m.2 m.1 n.1 hm hn' hWord

/-- Completing the two orientations produces exactly the original
curvature factor on every swap-invariant group of actual native
marks at the fixed physical root and offered type. -/
theorem off_thin_native_ordered_group_two_mul
    (N d : ℕ) (G : Graph) (e : Edge) (τ : Offer)
    (A : Finset DegreeGateHostMarkedObject)
    (hRoot : ∀ z∈A,z.1=e ∧ z.2.2=τ)
    (hAdmit : ∀ z∈A,∃ l r k,z∈degreeGateNativeMarkedSector N d l r k G)
    (hSwap : ∀ z∈A,offNativeSwapMarks z∈A)
    (b : ℝ) :
    let O := (longInjectiveOriginalRootMarkBank N d G e τ).filter (fun z=>z∈A)
    (∑ z∈A,degreeGateNativeMarkedCoefficient N d G 1 b z)=
      2*(∑ z∈O,degreeGateNativeMarkedCoefficient N d G 1 b z) := by
  intro O
  have hInv (z : DegreeGateHostMarkedObject) : offNativeSwapMarks (offNativeSwapMarks z)=z := by
    rcases z with ⟨f,⟨U,V⟩,t⟩
    rfl
  have hA : A=O∪O.map offNativeSwapMarks.toEmbedding := by
    ext z
    constructor
    · intro hz
      obtain ⟨l,r,k,hK⟩ := hAdmit z hz
      have ⟨hE,hT⟩ := hRoot z hz
      rcases (by simpa only [hE,hT] using off_thin_native_cell_original_orientation N d l r k G z hK :
        z∈longInjectiveOriginalRootMarkBank N d G e τ ∨
          offNativeSwapMarks z∈longInjectiveOriginalRootMarkBank N d G e τ) with h|h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hz⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨_,Finset.mem_filter.mpr ⟨h,hSwap z hz⟩,hInv z⟩)
    · intro hz
      rcases Finset.mem_union.mp hz with h|h
      · exact (Finset.mem_filter.mp h).2
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
        exact hSwap u (Finset.mem_filter.mp hu).2
  rw [hA]
  apply off_swap_union_weight
  · apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hz'
    exact off_thin_original_orientation_disjoint N d G e τ u (Finset.mem_filter.mp hu).1
      (Finset.mem_filter.mp hz).1
  · intro z _
    exact off_native_marked_coefficient_swap N d G 1 b z

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

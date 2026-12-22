module

public import TrueFourCycleThinPositiveFreshHost
public import TrueFourCycleThinNestedNativeCoverage
public import TrueFourCycleThinOriginalSectorReadout
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private theorem off_thin_fresh_cutoffs (n s e t : Bool) (copies a b J L : ℕ)
    (hRoom : a+b≤J) :
    offSecondSector n s e t copies (a+b) (if a≤L ∧ b≤L then a+b+1 else 0)=.returnLong ↔
      (offSecondSector n s e t copies (a+b) (J+1)=.returnShort ∧ (L<a ∨ L<b)) := by
  rw [off_first_return_long_iff,off_first_return_short_iff]
  by_cases h : a≤L ∧ b≤L
  · have hn : ¬(L<a ∨ L<b) := by omega
    simp [h,hn]
  · have hp : L<a ∨ L<b := by omega
    simp [h,hp,Nat.lt_succ_of_le hRoom]

private theorem off_thin_retained_fresh_compare
    (N d J L : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (h : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G) (hd : degreeGateNativePositiveCount N d G z≤J) :
    offThinOriginalMarkTag N d L G base z=.returnLong ↔
      offNativeSelectedMarkedSector N d z.2.1.1.length z.2.1.2.length
        (longInjectiveCommonCount z) (J+1) G base ⟨z,h⟩=.returnShort ∧
        (L<z.2.1.1.length-longInjectiveCommonCount z ∨ L<z.2.1.2.length-longInjectiveCommonCount z) := by
  let k := longInjectiveCommonCount z
  let l := z.2.1.1.length
  let r := z.2.1.2.length
  let M := offNativeSelectedMarkLift N d l r k G base z h
  have hRoot : z.1.1≤z.1.2 := by
    obtain ⟨e,he,hz⟩ := mem_biUnion.mp h
    obtain ⟨⟨m,n⟩,_,rfl⟩ := mem_image.mp hz
    exact (physicalCompleteGraph_labels N (List.mem_toFinset.mp (mem_filter.mp he).1)).1.le
  have hk := longInjective_common_count_spec z.2.1.1 z.2.1.2
  change k≤l ∧ k≤r ∧ _ at hk
  have hm := off_thin_native_cell_positive_count N d l r k G z h
  have hRoom : l-k+(r-k)≤J := by omega
  unfold offThinOriginalMarkTag
  dsimp only
  rw [dite_eq_left h]
  change M.sector M.third k (offThinRectangleCutoff L z)=.returnLong ↔
    (M.sector M.third k (J+1)=.returnShort ∧ (L<l-k ∨ L<r-k))
  rw [off_thin_native_mark_sector_readout M hRoot L,off_thin_native_mark_sector_readout_at M hRoot (J+1)]
  apply off_thin_fresh_cutoffs
  exact hRoom

/-- All retained, long fresh returns with a positive common history
belong to the actual priced bank, with the identical original mark. -/
theorem off_thin_native_positive_fresh_retained_iff
    (N d J L : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (h : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G) :
    z∈offThinPositiveFreshOriginalAtType N d J L G base z.1 z.2.2 ↔
      offThinOriginalMarkTag N d L G base z=.returnLong ∧
        0<longInjectiveCommonCount z ∧ degreeGateNativePositiveCount N d G z≤J := by
  let k := longInjectiveCommonCount z
  let l := z.2.1.1.length
  let r := z.2.1.2.length
  let a := l-k
  let b := r-k
  have hK := longInjective_common_count_spec z.2.1.1 z.2.1.2
  change k≤l ∧ k≤r ∧ _ at hK
  have hSize : degreeGateNativePositiveCount N d G z=k+a+b := by
    rw [off_thin_native_cell_positive_count N d l r k G z h]
    dsimp [a,b]
    omega
  have hCmp := off_thin_retained_fresh_compare N d J L G base z h
  constructor
  · intro hz
    obtain ⟨hz,_⟩ := mem_filter.mp hz
    obtain ⟨⟨k₀,a₀,b₀⟩,hf,hz⟩ := mem_biUnion.mp hz
    obtain ⟨u,hu,hEq⟩ := mem_map.mp hz
    have hNat : z∈degreeGateNativeMarkedSector N d (k₀+1+a₀) (k₀+1+b₀) (k₀+1) G :=
      hEq ▸ u.property
    obtain ⟨_,_,hl,hr,hk⟩ := longInjective_native_sector_unpack _ _ _ _ _ _ _ hNat
    have he : k=k₀+1 := longInjective_common_count_unique _ _ hk
    change l=k₀+1+a₀ at hl
    change r=k₀+1+b₀ at hr
    obtain ⟨hJ,hAB⟩ := (off_thin_fork_long_retained_mem J L _).mp hf
    change k₀+a₀+b₀+1≤J at hJ
    change L<a₀ ∨ L<b₀ at hAB
    have hD : degreeGateNativePositiveCount N d G z≤J := by rw [hSize]; dsimp [a,b]; omega
    have hEq₀ : (⟨z,hNat⟩ : {z // z∈degreeGateNativeMarkedSector N d
        (k₀+1+a₀) (k₀+1+b₀) (k₀+1) G})=u := Subtype.ext hEq.symm
    have hSel := off_thin_native_selected_sector_at_coordinates N d (k₀+1+a₀) (k₀+1+b₀)
      (k₀+1) (J+1) G base z hNat h
    rw [hEq₀, (mem_filter.mp hu).2.2] at hSel
    refine ⟨(hCmp hD).2 ⟨hSel.symm,?_⟩,by omega,hD⟩
    change L<a ∨ L<b
    dsimp [a,b]
    omega
  · rintro ⟨hTag,hk,hJ⟩
    obtain ⟨hS,hAB⟩ := (hCmp hJ).mp hTag
    let w : OffThinForkLayout := (k-1,a,b)
    have hW : w∈offThinForkLongRetained J L := (off_thin_fork_long_retained_mem J L w).mpr
      ⟨by change k-1+a+b+1≤J; omega,hAB⟩
    have hl : k-1+1+a=l := by dsimp [a]; omega
    have hr : k-1+1+b=r := by dsimp [b]; omega
    have hc : k-1+1=k := by omega
    have hNative : z∈degreeGateNativeMarkedSector N d (k-1+1+a) (k-1+1+b) (k-1+1) G := by
      rw [hl,hr,hc]
      exact h
    have hSelected := (off_thin_native_selected_sector_at_coordinates N d (k-1+1+a) (k-1+1+b)
      (k-1+1) (J+1) G base z hNative h).trans hS
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨w,hW,?_⟩,rfl⟩
    exact mem_map.mpr ⟨⟨z,hNative⟩,mem_filter.mpr ⟨mem_attach _ _,rfl,hSelected⟩,rfl⟩

#print axioms off_thin_native_positive_fresh_retained_iff
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

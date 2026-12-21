module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeCappedPartition
public import TrueFourCycleNativeInitialAcceptedPrefixAverage
@[expose] public section

/-! Reindex the exact finite owner roster by the same fixed length,
anchor and two endpoints used by the annealed exterior envelopes. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped BigOperators
noncomputable section
local instance : DecidableEq OpenWedgeChartCore := Classical.decEq _
local instance (n L v a c : ℕ) : Fintype (ValidAnchoredInitialLink n L v a c) := Fintype.ofFinite _

def OpenWedgeChartCore.anchored (v a c : ℕ) (C : OpenWedgeChartCore) : Prop :=
  C.path 0=a ∧ C.path (Fin.last C.len)=c ∧ ∀ j,v≠C.path j

theorem open_wedge_owner_roster_bounds {n q : ℕ} {C : OpenWedgeChartCore}
    (h : C∈nativeOpenWedgeOwnerRoster n q) : C.len≤2*q ∧ ∀ j,C.path j<n := by
  classical
  obtain ⟨L,hL,hs⟩ := Finset.mem_biUnion.mp h
  obtain ⟨xs,hxs,rfl⟩ := Finset.mem_image.mp hs
  refine ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hL),?_⟩
  obtain ⟨ys,_,rfl⟩ := Finset.mem_image.mp hxs
  intro i
  exact (ys i).isLt

theorem native_open_wedge_roster_anchored_sum (n q v a c : ℕ) (f : OpenWedgeChartCore→ℝ)
    (hZero : ∀ C,C∈nativeOpenWedgeOwnerRoster n q→¬C.anchored v a c→f C=0) :
    (∑ C∈nativeOpenWedgeOwnerRoster n q,f C)=
      ∑ L∈Finset.range (2*q+1),∑ x : ValidAnchoredInitialLink n L v a c,f ⟨L,x.val.val⟩ := by
  classical
  let S := (nativeOpenWedgeOwnerRoster n q).filter (OpenWedgeChartCore.anchored v a c)
  let W (L : ℕ) : Finset (ValidAnchoredInitialLink n L v a c) := Finset.univ
  let U := (Finset.range (2*q+1)).sigma W
  let point (x : Σ L,ValidAnchoredInitialLink n L v a c) : OpenWedgeChartCore := ⟨x.1,x.2.val.val⟩
  have hCover {x : Σ L,ValidAnchoredInitialLink n L v a c} (hx : x∈U) : point x∈S := by
    have hL := (Finset.mem_sigma.mp hx).1
    refine Finset.mem_filter.mpr ⟨native_open_wedge_owner_mem ?_ x.2.val.property.2.2,?_⟩
    · exact Nat.le_of_lt_succ (Finset.mem_range.mp hL)
    · exact ⟨x.2.val.property.1,x.2.val.property.2.1,x.2.property⟩
  have hInj : Function.Injective point := by
    rintro ⟨L,x⟩ ⟨M,y⟩ he
    have hn := congrArg OpenWedgeChartCore.len he
    change L=M at hn
    subst M
    have hs : x.val.val=y.val.val := by
      change OpenWedgeChartCore.mk L x.val.val = OpenWedgeChartCore.mk L y.val.val at he
      exact eq_of_heq (OpenWedgeChartCore.mk.inj he).2
    have ht : x=y := Subtype.ext (Subtype.ext hs)
    cases ht
    rfl
  have hSurj (C : OpenWedgeChartCore) (hC : C∈S) : ∃ x, ∃ _ : x∈U,point x=C := by
    obtain ⟨hin,hAnc⟩ := Finset.mem_filter.mp hC
    obtain ⟨hL,hLab⟩ := open_wedge_owner_roster_bounds hin
    rcases C with ⟨L,xs⟩
    exact ⟨⟨L,⟨⟨xs,hAnc.1,hAnc.2.1,hLab⟩,hAnc.2.2⟩⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hL),Finset.mem_univ _⟩,rfl⟩
  have hEq : (∑ x∈U,f (point x))=∑ C∈S,f C :=
    Finset.sum_bij (fun x _=>point x) (fun _ hx=>hCover hx)
      (fun _ _ _ _ he=>hInj he) hSurj (fun _ _=>rfl)
  have hFilter : (∑ C∈S,f C)=∑ C∈nativeOpenWedgeOwnerRoster n q,f C :=
    Finset.sum_subset (Finset.filter_subset _ _) (fun C hC hNot=>
      hZero C hC (fun hh=>hNot (Finset.mem_filter.mpr ⟨hC,hh⟩)))
  rw [←hFilter,←hEq]
  exact Finset.sum_sigma _ _ _

end
end JSP960.TrueFourCycle

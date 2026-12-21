module

public import CriticalQueryTrueResidualForestNativeCoreShortCatalog
public import CriticalQueryTrueResidualForestNativeRingHost
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private def nativeHoleTapeEquiv (H : Finset V) (i : Type*) :
    (i→H)≃{g : i→V // ∀ j,g j∈H} :=
  ⟨fun f=>⟨fun j=>(f j).val,fun j=>(f j).property⟩,
    fun f j=>⟨f.val j,f.property j⟩,
    fun _=>funext (fun _=>rfl),fun _=>Subtype.ext (funext (fun _=>rfl))⟩

set_option maxHeartbeats 3500000 in
private theorem native_hole_short_injective_weight_split
    (G : SimpleGraph V) (H : Finset V) (m : ℕ) :
    forestInjectiveCycleWeight (n:=m+3) (forestAdjMatrix G) =
      forestInjectiveCycleWeight (n:=m+3)
        (forestAdjMatrix (G.comap (Subtype.val : ↥H→V)))+
      ∑ g : Fin (m+3)→V,if Function.Injective g ∧ ∃ i,g i∈univ\H
        then forestCyclicTapeWeight (forestAdjMatrix G) g else 0 := by
  let U := G.comap (Subtype.val : ↥H→V)
  let w := fun g : Fin (m+3)→V=>if Function.Injective g
    then forestCyclicTapeWeight (forestAdjMatrix G) g else 0
  have hRest : forestInjectiveCycleWeight (n:=m+3) (forestAdjMatrix U)=
      ∑ g : Fin (m+3)→V,if (∀ i,g i∈H) then w g else 0 := by
    unfold forestInjectiveCycleWeight
    conv_rhs => rw [←sum_filter]
    have hFin : (univ : Finset {g : Fin (m+3)→V // ∀ j,g j∈H})=
        (univ : Finset (Fin (m+3)→V)).subtype (fun g=>∀ j,g j∈H) := by
      ext ⟨g,hg⟩
      simp
    rw [←sum_subtype_eq_sum_filter w,←hFin]
    refine Fintype.sum_equiv (nativeHoleTapeEquiv H (Fin (m+3))) _ _ ?_
    intro f
    change (if Function.Injective f then forestCyclicTapeWeight (forestAdjMatrix U) f else 0)=
      w (fun i=> (f i).val)
    have hf : Function.Injective (fun i=>(f i).val) ↔ Function.Injective f := by
      constructor
      · intro h x y hEq
        exact h (congrArg Subtype.val hEq)
      · intro h x y hEq
        exact h (Subtype.ext hEq)
    rw [show w (fun i=>(f i).val)=(if Function.Injective (fun i=>(f i).val)
      then forestCyclicTapeWeight (forestAdjMatrix U) f else 0) from rfl]
    by_cases hI : Function.Injective f
    · rw [if_pos hI,if_pos (hf.mpr hI)]
    · rw [if_neg hI,if_neg (fun e=>hI (hf.mp e))]
  rw [hRest,←sum_add_distrib]
  apply sum_congr rfl
  intro g _
  by_cases h : ∀ i,g i∈H
  · have hn : ¬∃ i,g i∈univ\H := by
      rintro ⟨i,hi⟩
      exact (mem_sdiff.mp hi).2 (h i)
    simp [h,hn,w,forestInjectiveCycleWeight]
  · have hh : ∃ i,g i∈univ\H := by
      push_neg at h
      obtain ⟨i,hi⟩ := h
      exact ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
    have hNot : ∃ i,g i∉H := by simpa using hh
    simp [h,hNot,w,forestInjectiveCycleWeight]

omit [Fintype V] [DecidableEq V] in
private theorem native_short_hole_NoTriangle
    (G : SimpleGraph V) (H : Finset V) (hTF : NoTriangle G) :
    NoTriangle (G.comap (Subtype.val : ↥H→V)) := by
  intro x y z hxy hxz hyz
  exact hTF x y z hxy hxz hyz

/-- Removed vertices cost their anchored three-step return bound. The same
count comparison applies to length four and five, for which no chord is
possible in either ambient triangle-free graph. -/
theorem native_pgw_short_hole_omission (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : NoTriangle G) (H : Finset V) (D S : ℝ) (hD : 0≤D) (hS : 0≤S)
    (hDeg : ∀x,degreeReal G x≤D) (hP3 : ∀x y,residualSimpleThreePaths G x y≤S) :
    let U := G.comap (Subtype.val : ↥H→V)
    (∀ k∈({4,5} : Finset ℕ),
      0≤2*(k:ℝ)*((forestCoreCatalogLength G k).card-(forestCoreCatalogLength U k).card:ℝ) ∧
      2*(k:ℝ)*((forestCoreCatalogLength G k).card-(forestCoreCatalogLength U k).card:ℝ)≤
        (k:ℝ)*((univ\H).card:ℝ)*((S+2*D)*D^(k-3))) := by
  intro U
  intro k hk
  have hG := forest_short_chordless_core_raw G hTF
  have hU := forest_short_chordless_core_raw U (native_short_hole_NoTriangle G H hTF)
  have hAux (m : ℕ) :
      0≤forestInjectiveCycleWeight (n:=m+3) (forestAdjMatrix G)-
          forestInjectiveCycleWeight (n:=m+3) (forestAdjMatrix U) ∧
      forestInjectiveCycleWeight (n:=m+3) (forestAdjMatrix G)-
          forestInjectiveCycleWeight (n:=m+3) (forestAdjMatrix U)≤
          ((m+3:ℕ):ℝ)*((univ\H).card:ℝ)*((S+2*D)*D^m) := by
    rw [native_hole_short_injective_weight_split G H m,add_sub_cancel_left]
    refine ⟨sum_nonneg (fun g _=>?_),
      forest_native_cyclic_omission G hTF (univ\H) D S hD hS hDeg hP3 m⟩
    split
    · apply prod_nonneg
      intro i _
      unfold forestAdjMatrix
      split <;> norm_num
    · exact le_rfl
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl | rfl
  · have hh := hAux 1
    rw [←hG.1,←hU.1,←mul_sub] at hh
    norm_num at hh ⊢
    exact hh
  · have hh := hAux 2
    rw [←hG.2,←hU.2,←mul_sub] at hh
    norm_num at hh ⊢
    exact hh

#print axioms native_pgw_short_hole_omission
end
end JSP960.CriticalQuery.FixedSample

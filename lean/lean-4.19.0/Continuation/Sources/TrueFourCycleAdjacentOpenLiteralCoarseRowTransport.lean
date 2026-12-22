module

-- Source only. Literal effective K receives the two all-endpoint coarse rows.
public import TrueFourCycleAdjacentOpenLiteralCoarseRowsFinal
public import TrueFourCycleAdjacentOpenExactActiveLength
public import TrueFourCycleAdjacentOpenEndpointCharges
public import TrueFourCycleAdjacentOpenLocalBoxSupport
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical Topology BigOperators
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _
local instance (n L v a c : ℕ) : Fintype (ValidAnchoredInitialLink n L v a c) := Fintype.ofFinite _

def adjacentOpenNativeActiveLengths (n : ℕ) : Finset ℕ :=
  (range (2*nativeTerminalDepth n+1)).filter (fun L=>2≤L ∧ 4*L≤nativeTerminalDepth n)

private theorem adjacent_open_effective_key_occupied_zero {n : ℕ}
    (hist : PrefixTrace (lowerCommonSteps n)) (w : AdjacentWedgeKey n)
    (hO : edge w.a.val w.c.val∈(host (physicalCompleteGraph n) hist).toFinset) :
    nativeAdjacentEffectiveByKey w hist=0 := by
  rw [adjacent_open_effective_by_key_active_lengths]
  apply sum_eq_zero
  intro L _
  apply sum_eq_zero
  intro x _
  have hC : conePathClosure x.val.val=edge w.a.val w.c.val := by
    unfold conePathClosure
    rw [x.val.property.1,x.val.property.2.1]
  unfold nativeOpenWedgeCanonicalEffectiveCell
  dsimp only
  rw [ite_eq_right fun h=>h.2.1 (hC.symm ▸ hO)]

private theorem adjacent_open_effective_key_not_live_spoke_zero {n : ℕ}
    (hist : PrefixTrace (lowerCommonSteps n)) (w : AdjacentWedgeKey n) (rev : Bool)
    (hO : (if rev then w.a else w.c)∉
      adjacentLocalLiveNbr (host (physicalCompleteGraph n) hist) w.v) :
    nativeAdjacentEffectiveByKey w hist=0 := by
  rw [adjacent_open_effective_by_key_active_lengths]
  apply sum_eq_zero
  intro L hL
  have hL' : 2≤L := (mem_filter.mp hL).2.1
  rw [adjacent_open_canonical_sum_live_subtype w hist hL']
  apply sum_eq_zero
  intro x _
  exfalso
  apply hO
  unfold adjacentLocalLiveNbr
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _,?_⟩
  cases rev
  · have H := x.property.1 (Fin.last L)
    change edge w.v.val (x.val.val.val (Fin.last L))∈_ at H
    rw [x.val.val.property.2.1] at H
    exact ⟨w.property.2.1,H⟩
  · have H := x.property.1 0
    change edge w.v.val (x.val.val.val 0)∈_ at H
    rw [x.val.val.property.1] at H
    exact ⟨w.property.1,H⟩

private theorem adjacent_open_fixed_dense_right_row {n : ℕ} (F : AdjacentWedgeKey n→ℝ)
    (v e : Fin n) :
    (∑ a : Fin n,adjacentOpenDenseWedge F v a e)=
      ∑ w : AdjacentWedgeKey n,if w.v=v ∧ w.c=e then F w else 0 := by
  let J (w : AdjacentWedgeKey n) := if w.v=v then F w else 0
  have hFold := adjacent_open_right_endpoint_fold J e
  have hL (w : AdjacentWedgeKey n) : (if w.c=e then J w else 0)=
      if w.v=v ∧ w.c=e then F w else 0 := by
    by_cases hv : w.v=v <;> by_cases he : w.c=e <;> simp [J,hv,he]
  have hR (u a : Fin n) : adjacentOpenDenseWedge J u a e=
      (if u=v then adjacentOpenDenseWedge F v a e else 0) := by
    by_cases hu : u=v
    · subst u
      by_cases h : v≠a ∧ v≠e ∧ a≠e <;> simp [adjacentOpenDenseWedge,J,AdjacentWedgeKey.v,h]
    · by_cases h : u≠a ∧ u≠e ∧ a≠e <;> simp [adjacentOpenDenseWedge,J,AdjacentWedgeKey.v,h,hu]
  simp_rw [hL,hR] at hFold
  have hS (u : Fin n) : (∑ a : Fin n,if u=v then adjacentOpenDenseWedge F v a e else 0)=
      if u=v then (∑ a : Fin n,adjacentOpenDenseWedge F v a e) else 0 := by
    by_cases h : u=v <;> simp [h]
  simp_rw [hS] at hFold
  rw [sum_eq_single v (fun u _ hu=>ite_eq_right hu) (fun h=>False.elim (h (mem_univ _))),ite_eq_left rfl] at hFold
  exact hFold.symm

private theorem adjacent_open_fixed_dense_oriented_mass {n : ℕ}
    (hist : PrefixTrace (lowerCommonSteps n)) (v e : Fin n) (rev : Bool) :
    (∑ a : Fin n,adjacentOpenDenseWedge (fun w=>
      |nativeAdjacentEffectiveByKey (if rev then adjacentOpenSwap n w else w) hist|) v a e)≤
      ∑ L∈adjacentOpenNativeActiveLengths n,adjacentOpenLiteralRowMass hist v e (!rev) L := by
  let G := host (physicalCompleteGraph n) hist
  let P (w : AdjacentWedgeKey n) : Prop :=
    w.v=v ∧ (if !rev then w.c else w.a)=e ∧ edge w.a.val w.c.val∉G.toFinset
  let W := {w // P w}
  let A (w : AdjacentWedgeKey n) := |nativeAdjacentEffectiveByKey w hist|
  have hReindex : (∑ w : AdjacentWedgeKey n,if w.v=v ∧ w.c=e then
      A (if rev then adjacentOpenSwap n w else w) else 0) =
      ∑ w : AdjacentWedgeKey n,if w.v=v ∧ (if !rev then w.c else w.a)=e then A w else 0 := by
    cases rev
    · rfl
    · exact Equiv.sum_comp (adjacentOpenSwap n) (fun w=>if w.v=v ∧ w.a=e then A w else 0)
  rw [adjacent_open_fixed_dense_right_row,hReindex]
  have hP (w : AdjacentWedgeKey n) : (if w.v=v ∧ (if !rev then w.c else w.a)=e then A w else 0) =
      if P w then A w else 0 := by
    by_cases h₁ : w.v=v ∧ (if !rev then w.c else w.a)=e
    · by_cases h₂ : edge w.a.val w.c.val∈G.toFinset
      · have hz : A w=0 := by unfold A; rw [adjacent_open_effective_key_occupied_zero hist w h₂,abs_zero]
        simp [P,hz]
      · rw [ite_eq_left h₁,ite_eq_left (show P w from ⟨h₁.1,h₁.2,h₂⟩)]
    · rw [ite_eq_right h₁,ite_eq_right (show ¬P w from fun H=>h₁ ⟨H.1,H.2.1⟩)]
  simp_rw [hP]
  have hW : (∑ w : AdjacentWedgeKey n,if P w then A w else 0)=∑ w : W,A w.val := by
    let f (w : AdjacentWedgeKey n) := if P w then A w else 0
    have h := Fintype.sum_subtype_add_sum_subtype P f
    change (∑ w : W,f w.val)+(∑ w : {w // ¬P w},f w.val)=∑ w,f w at h
    have h1 (w : W) : f w.val=A w.val := ite_eq_left w.property
    have h0 (w : {w // ¬P w}) : f w.val=0 := ite_eq_right w.property
    simp_rw [h1,h0,Finset.sum_const_zero,add_zero] at h
    exact h.symm
  rw [hW]
  let F := adjacentOpenNativeActiveLengths n
  let C (w : W) (L : ℕ)
      (x : {x : ValidAnchoredInitialLink n L w.val.v.val w.val.a.val w.val.c.val //
        adjacentLiteralOpenCellLive G w.val.v.val x.val.val}) :=
    nativeOpenWedgeCanonicalEffectiveCell n w.val.triangle w.val.v.val x.val.val.val
      w.val.roots (fun _=>1) hist
  have hEach (w : W) : A w.val≤∑ L∈F,∑ x,|C w L x| := by
    unfold A
    rw [adjacent_open_effective_by_key_active_lengths]
    change |∑ L∈F,_|≤_
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro L hL
    have hL' : 2≤L := (Finset.mem_filter.mp hL).2.1
    rw [adjacent_open_canonical_sum_live_subtype w.val hist hL']
    exact abs_sum_le_sum_abs _ _
  refine (sum_le_sum fun w _=>hEach w).trans_eq ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro L _
  symm
  exact Fintype.sum_sigma _

/-- This is the literal input consumed by the raw→safe local-box
contract, on the same accepted history and both passive orientations. -/
theorem eventually_adjacent_open_native_coarse_passive_rows :
    ∀ᶠ n : ℕ in atTop,∀ hist : PrefixTrace (lowerCommonSteps n),
      let G := host (physicalCompleteGraph n) hist
      let K := fun (w : AdjacentWedgeKey n)=>nativeAdjacentEffectiveByKey w hist
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) hist →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) G →
      0<lowerCommonD n →
      (∀ rev : Bool,∀ w,w.c∉adjacentLocalLiveNbr G w.v→
        K (if rev then adjacentOpenSwap n w else w)=0) ∧
      (∀ rev : Bool,∀ v c : Fin n,
        (∑ a : Fin n,adjacentOpenDenseWedge (fun w=>|K (if rev then adjacentOpenSwap n w else w)|)
          v a c)≤(n:ℝ)^(1/100:ℝ)) := by
  filter_upwards [eventually_adjacent_open_literal_factorial_rows 0] with n hN
  intro hist G K hG hNative hD
  constructor
  · intro rev w hw
    cases rev
    · exact adjacent_open_effective_key_not_live_spoke_zero hist w false hw
    · exact adjacent_open_effective_key_not_live_spoke_zero hist (adjacentOpenSwap n w) true hw
  · intro rev v c
    exact (adjacent_open_fixed_dense_oriented_mass hist v c rev).trans
      ((hN hist hG hNative hD (adjacentOpenNativeActiveLengths n)
        (fun _ hl=>(Finset.mem_filter.mp hl).2)).1 v c (!rev))

#print axioms eventually_adjacent_open_native_coarse_passive_rows
end
end JSP960.TrueFourCycle

module

-- Source only. Summed literal rows, for real effective cells only.
public import TrueFourCycleAdjacentOpenLiteralCoarseRows
public import TrueFourCycleAdjacentOpenNativeBareLinkRows
public import TrueFourCycleAdjacentOpenCoarseFactorialScale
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

def adjacentOpenLiteralRowMass {n : ℕ} (hist : PrefixTrace (lowerCommonSteps n))
    (v e : Fin n) (rev : Bool) (L : ℕ) : ℝ :=
  let G := host (physicalCompleteGraph n) hist
  ∑ j : AdjacentNativeOpenRowWords G L v e rev,
    |nativeOpenWedgeCanonicalEffectiveCell n j.1.val.triangle j.1.val.v.val j.2.val.val.val
      j.1.val.roots (fun _=>1) hist|

private theorem adjacent_open_word_fixed_edge_mem {n : ℕ} {G : Graph} {L : ℕ}
    {v e : Fin n} {rev : Bool} (j : AdjacentNativeOpenRowWords G L v e rev) :
    edge v.val e.val∈G.toFinset := by
  have hv := j.1.property.1
  cases rev
  · have he : j.1.val.a=e := j.1.property.2.1
    have hh := j.2.property.1 0
    change edge j.1.val.v.val (j.2.val.val.val 0)∈G.toFinset at hh
    rwa [j.2.val.val.property.1,hv,he] at hh
  · have he : j.1.val.c=e := j.1.property.2.1
    have hh := j.2.property.1 (Fin.last L)
    change edge j.1.val.v.val (j.2.val.val.val (Fin.last L))∈G.toFinset at hh
    rwa [j.2.val.val.property.2.1,hv,he] at hh

set_option maxHeartbeats 6000000 in
/-- Total untagged/tail row bound with an actually fixed endpoint.
A nonhost initial edge has an empty source, not an n-sized row. -/
theorem eventually_adjacent_open_literal_factorial_rows (B : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (hist : PrefixTrace (lowerCommonSteps n)),
      let G := host (physicalCompleteGraph n) hist
      let D := lowerCommonD n
      let m := ⌈(Real.log (n:ℝ))^2⌉₊
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) hist →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) G → 0<D →
      ∀ (F : Finset ℕ), (∀ l∈F,2≤l ∧ 4*l≤nativeTerminalDepth n) →
      (∀ (v e : Fin n) (rev : Bool), (∑ l∈F,adjacentOpenLiteralRowMass hist v e rev l)≤
        (n:ℝ)^(1/100:ℝ)) ∧
      ((∀ l∈F,m≤l) → ∀ rev : Bool,
        (∑ v : Fin n,∑ e : Fin n,∑ l∈F,adjacentOpenLiteralRowMass hist v e rev l)≤(n:ℝ)^(-B)) := by
  filter_upwards [eventually_adjacent_open_literal_coarse_fixed_orientation,
    eventually_adjacent_open_homogeneous_coarse_scale B,eventually_ge_atTop (1:ℕ)]
    with n hEach hScale hn
  intro hist G D m hGood hNative hD F hF
  let U := Real.log (1+2*D)/2
  let Q := effectiveProxySafeProfile D 1
  have hU : 0≤U := by unfold U; exact div_nonneg (Real.log_nonneg (by nlinarith only [hD.le])) (by norm_num)
  have hQ : 0<Q := by unfold Q effectiveProxySafeProfile effectiveLinkPhysicalProfile; positivity
  have hInv : (12/Q)=12*Real.exp U := by
    unfold Q effectiveProxySafeProfile effectiveLinkPhysicalProfile U
    simp only [max_eq_right (zero_le_one : (0:ℝ)≤1),mul_one,div_div_eq_mul_div,div_one]
    rw [show Real.log (1+2*D)/2=Real.log (1+2*D)*(1/2) by ring,
      Real.exp_mul,Real.exp_log (by positivity),Real.sqrt_eq_rpow]
  have hRow (v e : Fin n) (rev : Bool) (l : ℕ) (hl : l∈F) :
      adjacentOpenLiteralRowMass hist v e rev l≤(12/Q)*((512*U)^l/(l.factorial:ℝ)) := by
    by_cases he : edge v.val e.val∈G.toFinset
    · have hV : v.val∈graphEndpoints G := by
        change v.val∈G.toFinset.image Prod.fst ∪ G.toFinset.image Prod.snd
        rcases spoke_endpoint v.val e.val with h|h
        · exact mem_union_left _ (mem_image.mpr ⟨_,he,h⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨_,he,h⟩)
      let u : effectivePhysicalSpoke G ⟨v.val,hV⟩ := ⟨⟨_,he⟩,spoke_endpoint v.val e.val⟩
      exact hEach l v e rev hist hV u rfl
        (adjacent_open_native_endpoint_bare_link_rows hn native_c4_cut_a_pos hNative hD _) (hF l hl).1
        (hF l hl).2 hD hGood hNative
    · unfold adjacentOpenLiteralRowMass
      dsimp only
      refine le_trans (le_of_eq (Finset.sum_eq_zero (fun j _=>False.elim (he (adjacent_open_word_fixed_edge_mem j))))) ?_
      positivity
  have hSum (v e : Fin n) (rev : Bool) :
      (∑ l∈F,adjacentOpenLiteralRowMass hist v e rev l)≤
        (12/Q)*(∑ l∈F,(512*U)^l/(l.factorial:ℝ)) := by
    rw [mul_sum]
    exact sum_le_sum (hRow v e rev)
  have hRegular : (12/Q)*Real.exp (512*U)=12*Real.exp (513*U) := by
    rw [hInv,mul_assoc,←Real.exp_add]; congr 2; ring
  have hLong : (12/Q)*(Real.exp (1024*U)/(2:ℝ)^m)=
      12*Real.exp (1025*U)/(2:ℝ)^m := by
    rw [hInv,←mul_div_assoc,mul_assoc,←Real.exp_add]; congr 3; ring
  constructor
  · intro v e rev
    exact (hSum v e rev).trans ((mul_le_mul_of_nonneg_left
      (adjacent_open_finite_factorial_total F hU) (by positivity)).trans (hRegular.trans_le hScale.1))
  · intro hM rev
    have hL (v e : Fin n) :
        (∑ l∈F,adjacentOpenLiteralRowMass hist v e rev l)≤
          12*Real.exp (1025*U)/(2:ℝ)^m :=
      (hSum v e rev).trans ((mul_le_mul_of_nonneg_left (adjacent_open_finite_factorial_mass F hU hM)
        (by positivity)).trans_eq hLong)
    have hBound := sum_le_sum (s:=(univ : Finset (Fin n))) fun v _=>
      sum_le_sum (s:=(univ : Finset (Fin n))) fun e _=>hL v e
    refine hBound.trans ?_
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_two (n:ℝ),mul_assoc,U,D,m] using hScale.2

#print axioms eventually_adjacent_open_literal_factorial_rows
end
end JSP960.TrueFourCycle

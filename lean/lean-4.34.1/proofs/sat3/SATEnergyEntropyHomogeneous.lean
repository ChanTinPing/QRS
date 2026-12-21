module

public import SATEnergyCostHead
@[expose] public section

/-! Conditional entropy of a finite hidden state with an arbitrary
report alphabet.  A single dominating measure can be used for both
experiments: the modulus depends on the hidden alphabet alone. -/
noncomputable section
open scoped Classical Topology
open Finset MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport.Cavity
variable {I : Type} [Fintype I]

def hrow (x : I → ℝ) : ℝ := cash (∑ i, x i) - ∑ i, cash (x i)

theorem hrow_cont : Continuous (hrow : (I → ℝ) → ℝ) :=
  (Real.continuous_mul_log.comp (continuous_finsetSum _ fun i _ => continuous_apply i)).sub
    (continuous_finsetSum _ fun i _ => Real.continuous_mul_log.comp (continuous_apply i))

theorem hrow_scale (c : ℝ) (x : I → ℝ) :
    hrow (fun i => c*x i) = c*hrow x := by
  unfold hrow
  rw [← mul_sum,scale_cash]
  simp_rw [scale_cash c (x _)]
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  ring

theorem hrow_cube (I : Type) [Fintype I] (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : I → ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
      |hrow x - hrow y| ≤ ε + C * ∑ i, |x i - y i| := by
  have hc : IsCompact (Set.Icc (0 : I → ℝ) 1) := isCompact_Icc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hrow_cont.continuousOn
  obtain ⟨δ,hδ,hd⟩ :=
    Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous
      hrow_cont.continuousOn) ε he
  refine ⟨2*|M|/δ,by positivity,?_⟩
  intro x y hx hy
  rw [←Real.dist_eq]
  by_cases h : dist x y < δ
  · exact (hd x hx y hy h).le.trans (le_add_of_nonneg_right (by positivity))
  have ht : δ ≤ ∑ i, |x i - y i| := by
    apply (le_of_not_gt h).trans
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ∑ i, |x i - y i|)).mpr
    intro i
    rw [Real.norm_eq_abs, Pi.sub_apply]
    exact single_le_sum (f:=fun i => |x i - y i|) (fun i _ => abs_nonneg _) (mem_univ i)
  have hh := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*|M|/δ)
  rw [div_mul_cancel₀ _ hδ.ne'] at hh
  apply (dist_le_norm_add_norm _ _).trans
  linarith only [hh,hM x hx,hM y hy,le_abs_self M,he]

theorem hrow_tv (I : Type) [Fintype I] (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : I → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      |hrow x - hrow y| ≤ ε * ((∑ i,x i)+(∑ i,y i)) + C * ∑ i, |x i - y i| := by
  obtain ⟨C,hC,h⟩ := hrow_cube I ε he
  refine ⟨C,hC,?_⟩
  intro x y hx hy
  let t := (∑ i,x i)+(∑ i,y i)
  have hs (u : I → ℝ) (hu : ∀ i,0 ≤ u i) (i : I) : u i ≤ ∑ j,u j :=
    single_le_sum (f:=u) (fun j _ => hu j) (mem_univ i)
  have ha : ∀ i, x i ≤ t := fun i => (hs x hx i).trans
    (le_add_of_nonneg_right (sum_nonneg fun j _ => hy j))
  have hb : ∀ i, y i ≤ t := fun i => (hs y hy i).trans
    (le_add_of_nonneg_left (sum_nonneg fun j _ => hx j))
  by_cases ht : 0 < t
  · let a := fun i => x i/t
    let b := fun i => y i/t
    have ax : (fun i => t*a i) = x := funext fun i => mul_div_cancel₀ _ ht.ne'
    have by' : (fun i => t*b i) = y := funext fun i => mul_div_cancel₀ _ ht.ne'
    have hc := h a b ⟨fun i => div_nonneg (hx i) ht.le,fun i => (div_le_one ht).mpr (ha i)⟩
      ⟨fun i => div_nonneg (hy i) ht.le,fun i => (div_le_one ht).mpr (hb i)⟩
    change |hrow x - hrow y| ≤ ε*t + C * _
    rw [←ax,←by',hrow_scale,hrow_scale,←mul_sub,abs_mul,abs_of_pos ht]
    simp_rw [←mul_sub,abs_mul,abs_of_pos ht,←mul_sum]
    exact (mul_le_mul_of_nonneg_left hc ht.le).trans_eq (by ring)
  · have hx0 : x = 0 := funext fun i => le_antisymm ((ha i).trans (le_of_not_gt ht)) (hx i)
    have hy0 : y = 0 := funext fun i => le_antisymm ((hb i).trans (le_of_not_gt ht)) (hy i)
    simp [hx0,hy0]

#print axioms hrow_tv
end Response.SATModel.ReverseReport.Cavity

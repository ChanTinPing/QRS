module

public import TrueFourCycleNativeTerminalVariance
public import TrueFourCycleNativeTerminalPhysicalIndex
@[expose] public section

/-! From endpoint variance to a finite accepted-prefix expectation.
The two annealed contributions use the actual prefix law; a bad
prefix is never divided out or assumed independent of the suffix. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open Filter MeasureTheory
open scoped BigOperators Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem eventually_annealed_native_C4_variance_from_high_control {a : ℝ} (ha : 0<a)
    (haThin : a≤2*sharedCutEta) :
    ∀ᶠ n : ℕ in atTop,∀ (T : Finset Offer) (g : Graph),
    let H := lowerCommonSteps n
    let Q := prefixLaw T H g
    ∀ (keep : PrefixTrace H→Prop) (p : ℝ),
      0≤p → p≤(n:ℝ)^(-99/200:ℝ) →
      (∀ h,keep h → NativeTerminalEndpoint n a T (host g h) ∧ NativeTerminalC4Geometry n (host g h)) →
      (∑ h∈Q.outcomes,Q.weight h*(if keep h then nativeTerminalHighSum n T (host g h) else 0))≤
        (n:ℝ)^(-12:ℝ) →
      (∑ h∈Q.outcomes,Q.weight h*(if keep h then nativeTerminalC4Variance n T (host g h) p else 0))≤
        (n:ℝ)^(299/100:ℝ) := by
  filter_upwards [eventually_native_terminal_C4_variance_at_endpoint,
    eventually_native_terminal_repivot_at_endpoint ha haThin,eventually_ge_atTop (2:ℕ)]
    with n hVar hRep hn
  intro T g H Q keep p hp hp' hKeep hHigh
  let N := (n:ℝ)
  let L := N^(53/50:ℝ)/2
  let S := N^(193/100:ℝ)
  let F (h : PrefixTrace H) := if keep h then nativeTerminalHighSum n T (host g h) else 0
  have hL : 0≤L := by unfold L; positivity
  have hS : 0≤S := by unfold S; positivity
  have hOne (h : PrefixTrace H) :
      (if keep h then nativeTerminalC4Variance n T (host g h) p else 0)≤ L*(S+2*F h) := by
    by_cases hk : keep h
    · rw [ite_eq_left hk]
      have hV := hVar T (host g h) p (hKeep h hk).2 hp hp'
      have hC := hRep T (host g h) (hKeep h hk).1
      exact hV.trans (mul_le_mul_of_nonneg_left (by simpa only [F,ite_eq_left hk] using hC) hL)
    · simp only [F,ite_eq_right hk,mul_zero,add_zero]
      exact mul_nonneg hL hS
  have hN : 2≤N := by change (2:ℝ)≤(n:ℝ); exact_mod_cast hn
  have hN0 : 0<N := by linarith
  have hR : 2*N^(-12:ℝ)≤S := by
    have hP : N^(-12:ℝ)≤N^((193/100:ℝ)-1) :=
      Real.rpow_le_rpow_of_exponent_le (show 1≤N by linarith) (by norm_num)
    have h := (mul_le_mul_of_nonneg_right hN (by positivity : 0≤N^(-12:ℝ))).trans
      (mul_le_mul_of_nonneg_left hP hN0.le)
    have hE : N*N^((193/100:ℝ)-1)=S := by
      conv_lhs => lhs; rw [←Real.rpow_one N]
      rw [←Real.rpow_add hN0]
      unfold S
      congr 1
      ring
    exact h.trans_eq hE
  calc
    _ ≤ ∑ h∈Q.outcomes,Q.weight h*(L*(S+2*F h)) :=
      Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_left (hOne h) (Q.weight_nonneg h hh))
    _ = L*(S+2*(∑ h∈Q.outcomes,Q.weight h*F h)) := by
      simp_rw [show ∀ x y : ℝ, x*(L*(S+2*y))=L*(x*(S+2*y)) by intros; ring]
      rw [←Finset.mul_sum]
      simp_rw [mul_add,show ∀ x y : ℝ,x*(2*y)=2*(x*y) by intros; ring]
      rw [Finset.sum_add_distrib,←Finset.sum_mul,Q.total,one_mul,←Finset.mul_sum]
      ring
    _ ≤ L*(S+2*N^(-12:ℝ)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hHigh (by norm_num)) S) hL
    _ ≤ L*(S+S) := mul_le_mul_of_nonneg_left (add_le_add_right hR S) hL
    _ = _ := by
      have h : L*(S+S)=N^(53/50:ℝ)*S := by unfold L; ring
      rw [h]
      unfold S
      rw [←Real.rpow_add hN0]
      congr 1
      norm_num

end
end JSP960.TrueFourCycle


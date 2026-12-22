module

public import TerminalEdgeMassNativeSuffixVariance
public import TrueFourCycleNativeTerminalGuardProbability
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open Filter MeasureTheory
open scoped Classical BigOperators Topology
noncomputable section

theorem eventually_annealed_native_edge_mass_variance {u a : ℝ} (hu : 0<u) (ha : 0<a)
    (haThin : a≤2*sharedCutEta) (δ : ℕ→ℝ)
    (hδ : ∀ᶠ n : ℕ in atTop,0≤δ n ∧ δ n≤(n:ℝ)^(-u)) :
    ∀ᶠ n : ℕ in atTop,∀ (T : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop),
    let H := lowerCommonSteps n
    let Q := prefixLaw T H g
    ∀ (keep : PrefixTrace H→Prop),
      (∀ h,keep h → traceGood good 0 g h ∧ NativeTerminalEndpoint n a T (host g h)) →
      InducedSpreadTracker T good (nativeTerminalWidth n) H n (lowerCommonM₀ n) (δ n) (lowerCommonEll n) →
      Canonical g → T.card≤n^3 → g.toFinset.card≤n^2 →
      (∑ h∈Q.outcomes,Q.weight h*(if keep h then nativeTerminalEdgeVariance n T (host g h) else 0))≤
        (n:ℝ)^(193/100:ℝ) := by
  filter_upwards [eventually_native_terminal_high_sum hu ha haThin δ hδ,
    eventually_native_terminal_repivot_at_endpoint ha haThin,eventually_ge_atTop (2:ℕ)] with n hHigh hRep hn
  intro T g good H Q keep hKeep hTrack hCanon hT hE
  have hHigh' := hHigh T g good keep hKeep hTrack hCanon hT hE
  let N := (n:ℝ)
  let S := N^(193/100:ℝ)
  let F (h : PrefixTrace H) := if keep h then nativeTerminalHighSum n T (host g h) else 0
  have hS : 0≤S := by unfold S; positivity
  have hOne (h : PrefixTrace H) :
      (if keep h then nativeTerminalEdgeVariance n T (host g h) else 0)≤ (1/2:ℝ)*S+F h := by
    by_cases hk : keep h
    · rw [ite_eq_left hk]
      have hC := hRep T (host g h) (hKeep h hk).2
      refine (native_terminal_edge_variance_le_repivot n T (host g h)).trans ?_
      exact (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ)≤1/2)).trans_eq (by dsimp [F,S,N]; rw [ite_eq_left hk]; ring)
    · simp only [F,ite_eq_right hk,add_zero]
      positivity
  have hN : 2≤N := by change (2:ℝ)≤(n:ℝ); exact_mod_cast hn
  have hN0 : 0<N := by linarith
  have hR : N^(-12:ℝ)≤S/2 := by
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
    rw [hE] at h
    linarith only [h]
  calc
    _ ≤ ∑ h∈Q.outcomes,Q.weight h*((1/2:ℝ)*S+F h) :=
      Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_left (hOne h) (Q.weight_nonneg h hh))
    _ = (1/2:ℝ)*S+(∑ h∈Q.outcomes,Q.weight h*F h) := by
      simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,Q.total,one_mul]
    _ ≤ (1/2:ℝ)*S+N^(-12:ℝ) := add_le_add_right hHigh' _
    _ ≤ _ := by change (1/2:ℝ)*S+N^(-12:ℝ)≤S; linarith only [hR]

#print axioms eventually_annealed_native_edge_mass_variance

end
end JSP960.TrueFourCycle

module

public import TrueFourCycleNativeTerminalRankTransfer
@[expose] public section

/-! Translate the true kept-prefix variance into an explicit
probability bound on one original terminal ranking. This is exactly
the observable needed to replace the genuine clock suffix by its
conditional mean. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open Filter
open scoped BigOperators Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem finite_chebyshev_about_center {X : Type*} (Q : OutcomeLaw X) (f : X→ℝ)
    (c τ : ℝ) (hτ : 0<τ) :
    prob Q (fun x => decide (τ≤|f x-c|)) ≤
      (mean Q (fun x => (f x-c)^2))/τ^2 := by
  unfold prob mean
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro x hx
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg x hx)
  by_cases h : τ≤|f x-c|
  · simp only [decide_eq_true h,bit,ite_true]
    apply (le_div_iff₀ (by positivity : 0<τ^2)).mpr
    rw [one_mul,←sq_abs (f x-c)]
    exact pow_le_pow_left₀ hτ.le h 2
  · simpa [h,bit] using (show 0≤(f x-c)^2/τ^2 by positivity)

theorem mixed_c4_deviation_from_variance (n H : ℕ) (T : Finset Offer) (g : Graph)
    (keep : PrefixTrace H→Prop) (p τ : ℝ) (hτ : 0<τ) :
    let Q := prefixLaw T H g
    prob (mixedLaw T H g) (fun x => decide (keep x.1 ∧ τ≤
      |nativeTerminalC4Score n (suffixTerminal T (host g x.1) x.2) p -
        nativeTerminalC4Mean n T (host g x.1) p|)) ≤
    (∑ h∈Q.outcomes,Q.weight h*(if keep h then nativeTerminalC4Variance n T (host g h) p else 0))/τ^2 := by
  intro Q
  let f (h : PrefixTrace H) (o : SuffixRanks T (host g h)) :=
    nativeTerminalC4Score n (suffixTerminal T (host g h) o) p
  let c (h : PrefixTrace H) := nativeTerminalC4Mean n T (host g h) p
  change mean (mixedLaw T H g) (fun x => bit (decide (keep x.1 ∧ τ≤|f x.1 x.2-c x.1|)))≤_
  have hComp := compound_mean Q (fun h => suffixLaw T (host g h))
    (fun h r => bit (decide (keep h ∧ τ≤|f h r-c h|)))
  change (mean (BookJointSurvival.compoundLaw Q (fun h => suffixLaw T (host g h)))
    (fun x => bit (decide (keep x.1 ∧ τ≤|f x.1 x.2-c x.1|))))≤_
  rw [hComp]
  unfold mean
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro h hh
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg h hh)
  by_cases hk : keep h
  · rw [ite_eq_left hk,native_terminal_variance_rank_exact]
    simpa only [hk,true_and,prob,f,c] using! finite_chebyshev_about_center (suffixLaw T (host g h)) (f h) (c h) τ hτ
  · simp [hk,bit]

theorem eventually_native_terminal_rank_noise {u a : ℝ} (hu : 0<u) (ha : 0<a)
    (haThin : a≤2*sharedCutEta) (δ : ℕ→ℝ)
    (hδ : ∀ᶠ n : ℕ in atTop,0≤δ n ∧ δ n≤(n:ℝ)^(-u)) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ (T : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop),
    let H := lowerCommonSteps n
    ∀ (keep : PrefixTrace H→Prop) (p : ℝ),
      0≤p → p≤(n:ℝ)^(-99/200:ℝ) →
      (∀ h,keep h → traceGood good 0 g h ∧
        NativeTerminalEndpoint n a T (host g h) ∧ NativeTerminalC4Geometry n (host g h)) →
      InducedSpreadTracker T good (nativeTerminalWidth n) H n (lowerCommonM₀ n) (δ n) (lowerCommonEll n) →
      g.Nodup → Canonical g → T.card≤n^3 → g.toFinset.card≤n^2 →
      prob (actualRankLaw T) (fun r =>
        let h := acceptedTrace H (scan g (rankList r)).2
        decide (keep h ∧ ε*(n:ℝ)^(3/2:ℝ)≤
          |nativeTerminalC4Score n (actualRankTerminal T g r) p -
            nativeTerminalC4Mean n T (host g h) p|)) ≤
        (n:ℝ)^(-1/100:ℝ)/ε^2 := by
  filter_upwards [eventually_annealed_native_C4_variance hu ha haThin δ hδ,eventually_ge_atTop (1:ℕ)]
    with n hErr hn
  intro T g good H keep p hp hp' hKeep hTrack hG hCanon hO hE
  let N := (n:ℝ)
  let τ := ε*N^(3/2:ℝ)
  have hN : 0<N := by change (0:ℝ)<(n:ℝ); exact_mod_cast (show 0<n by omega)
  let q (h : PrefixTrace H) (G : Graph) := decide (keep h ∧ τ≤
    |nativeTerminalC4Score n G p-nativeTerminalC4Mean n T (host g h) p|)
  have hm := mixed_joint_probability_eq_one_rank T H g hG q (Fintype.equivFin (OfferType T.toList)).symm
  change prob (actualRankLaw T) (fun r => q (acceptedTrace H (scan g (rankList r)).2)
    (terminalGraph g Subtype.val r)) ≤ _
  apply hm.ge.trans
  apply (mixed_c4_deviation_from_variance n H T g keep p τ (mul_pos hε (by positivity))).trans
  apply (div_le_div_of_nonneg_right (hErr T g good keep p hp hp' hKeep hTrack hCanon hO hE)
    (by positivity : 0≤τ^2)).trans_eq
  unfold τ
  rw [mul_pow,←Real.rpow_mul_natCast hN.le,
    show (3/2:ℝ)*(2:ℕ)=3 by norm_num,div_mul_eq_div_div_swap,←Real.rpow_sub hN]
  congr 2
  norm_num

end
end JSP960.TrueFourCycle


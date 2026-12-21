module

public import TrueFourCyclePrefixCenterTerminalMean
public import TrueFourCyclePrefixCenterScalar
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter JSP960.CriticalQuery.FixedSample JSP960.TerminalDegreeAdaptive
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

def nativePrefixCenterAt (n s : ℕ) (r : OriginalRank n) : ℝ :=
  2*nativeTerminalEdgeMassMean n (physicalCompleteOffers n)
    (host (physicalCompleteGraph n)
      (acceptedTrace s (scan (physicalCompleteGraph n) (rankList r)).2))/((n:ℝ)*((n:ℝ)-1))

theorem native_terminal_edge_mass_mean_suffix_eq (n : ℕ) (T : Finset Offer) (g : Graph) :
    nativeTerminalEdgeMassMean n T g =
      mean (suffixLaw T g) (fun r=>nativeTerminalEdgeMassScore n (suffixTerminal T g r)) := by
  simpa only [nativeTerminalEdgeMassMean,rootMean,id_eq] using
    exact_suffix_edge_mass_functional n T g id

theorem native_prefix_center_tail_from_degree (k : ℝ) (hk : 0≤k) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, ∀ η > 0,
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>decide
          (η≤|nativePrefixCenterAt n s r-nativeDegreeScale n/((n:ℝ)-1)|)) ≤
        (terminalHostDegreeRadius n*((n:ℝ)*nativeDegreeScale n/2)+2*(n:ℝ)^2*(n:ℝ)^(-k)) /
          (η*((n:ℝ)*((n:ℝ)-1))/2) := by
  filter_upwards [native_terminal_edgemass_mean_abs_degree_bound k hk,eventually_ge_atTop (2:ℕ)]
    with n hMean hn
  intro s η hη
  let N : ℝ := n
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let c := N*nativeDegreeScale n/2
  let L := η*(N*(N-1))/2
  have hn1 : 2≤N := by dsimp [N]; exact_mod_cast hn
  have hn0 : 0<N := by linarith
  have hn' : 0<N-1 := by linarith
  have hL : 0<L := by unfold L; positivity
  let e := (Fintype.equivFin (OfferType T.toList)).symm
  have hb := accepted_prefix_conditional_mean_tail T s g (completeInitial_nodup n)
    (nativeTerminalEdgeMassScore n) c L hL e
  simp_rw [←native_terminal_edge_mass_mean_suffix_eq] at hb
  change _≤mean (actualRankLaw T) (fun r=>|nativeTerminalEdgeMassScore n
    (actualRankTerminal T g r)-c|)/L at hb
  have hNat (r : OriginalRank n) : nativeTerminalEdgeMassScore n
      (actualRankTerminal T g r)=nativeActualTerminalEdges n r :=
    native_terminal_edge_score_eq_original_count n r
  simp_rw [hNat] at hb
  let f := fun w : PrefixTrace s => decide
    (L≤|nativeTerminalEdgeMassMean n T (host g w)-c|)
  have hR := rank_accepted_prefix_probability T s g (completeInitial_nodup n) f
  have hEq (r : OriginalRank n) :
      η≤|nativePrefixCenterAt n s r-nativeDegreeScale n/(N-1)| ↔
        L≤|nativeTerminalEdgeMassMean n T (host g (acceptedTrace s (scan g (rankList r)).2))-c| := by
    let M := nativeTerminalEdgeMassMean n T (host g (acceptedTrace s (scan g (rankList r)).2))
    have hCal : nativePrefixCenterAt n s r-nativeDegreeScale n/(N-1) = (2*(M-c))/(N*(N-1)) := by
      change 2*M/(N*(N-1))-nativeDegreeScale n/(N-1)=_
      unfold c
      field_simp [hn0.ne',hn'.ne']
      ring
    rw [hCal,abs_div,abs_of_pos (mul_pos hn0 hn'),abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),
      le_div_iff₀ (mul_pos hn0 hn')]
    change η*(N*(N-1)) ≤ 2*|M-c| ↔ L≤|M-c|
    dsimp [L]
    constructor <;> intro H <;> linarith
  have hBool : (fun r : OriginalRank n=>decide (η≤|nativePrefixCenterAt n s r-nativeDegreeScale n/(N-1)|)) =
      (fun r=> f (acceptedTrace s (scan g (rankList r)).2)) := by
    funext r
    exact congrArg (fun p : Prop=>Classical.propDecidable p |>.decide) (propext (hEq r))
  change prob (actualRankLaw T) (fun r=>decide (η≤|nativePrefixCenterAt n s r-nativeDegreeScale n/(N-1)|))≤_
  rw [hBool]
  change prob (actualRankLaw T) (fun r=> f (acceptedTrace s (scan g (rankList r)).2))≤_
  rw [hR]
  exact hb.trans (div_le_div_of_nonneg_right hMean hL.le)

#print axioms native_prefix_center_tail_from_degree
end
end JSP960.TrueFourCycle

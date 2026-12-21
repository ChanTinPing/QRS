module

public import TrueFourCycleNativeInitialActualScore
@[expose] public section

/-! The full finite sum of the actual stopped initial-preplant
sector, over both open-link lengths and marks. There is no
conditional probability ratio at a rare prefix event. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.AnnealFixed
open JSP960.BookSingleSurvival.IntegerCut
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance (N L v a b : ℕ) : Fintype (InitialAdditionalEdgeTemplates N L v a b) :=
  by
    unfold InitialAdditionalEdgeTemplates ValidAnchoredInitialLink
    exact Fintype.ofFinite _

set_option maxHeartbeats 2200000 in
theorem actualInitialSignedHostPrice_expand (L q row : ℕ) (D : ℝ) :
    actualInitialSignedHostPrice (L+1) q row D =
      ∑ k∈Finset.range (q+1),
        (4*5^(L+1)*(3*((L:ℝ)+1)+2)*(3*(row:ℝ))^k)*
        (D^3*((L:ℝ)+(k:ℝ)+2)^3*((48*paidWindowMass D 1)^(L+k+1)/((L+k+1).factorial:ℝ))) := by
  let f (k : ℕ) : ℝ := ((4*5^(L+1)*(3*(L+1)+2)*(3*row)^k:ℕ):ℝ)*
    (D^3*((L+1+k+1:ℕ):ℝ)^3*((48*paidWindowMass D 1)^(L+1+k)/((L+1+k).factorial:ℝ)))
  change (∑ k : Fin (q+1),f k.val) = _
  rw [Fin.sum_univ_eq_sum_range f]
  apply Finset.sum_congr rfl
  intro k _
  unfold f
  push_cast
  have he : L+1+k=L+k+1 := by omega
  rw [he]
  have hReal : (L:ℝ)+1+(k:ℝ)+1=(L:ℝ)+(k:ℝ)+2 := by ring
  rw [hReal]

set_option maxHeartbeats 3700000 in
theorem eventually_actual_prefix_initial_stopped_sector {α : ℝ} (hα : 0<α)
    (hThin : α≤2*(1/10000000000:ℝ)) :
    ∀ᶠ n : ℕ in atTop,∀ (all : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop)
      (T : Offer) (cap steps M v a b : ℕ) (t₀ t₁ t₂ : ℝ) {m₀ δ ell : ℝ}
      (_hMass : 0<m₀-3*(steps:ℝ)) (_hδ : 0≤δ) (_hEll : 0≤ell)
      (_hTracker : InducedSpreadTracker all good cap steps n m₀ δ ell)
      (_hCanon : ∀ e∈g.toFinset,e.1<e.2)
      (_hSmall : inducedSpreadLoss cap n ((m₀-3*(steps:ℝ))/m₀) δ ell≤1)
      (_hCap : 5+2*M≤cap),
      let P := prefixLaw all steps g
      let p := paddedPrefixDensity cap steps n m₀ δ ell
      let D := lowerCommonD n
      (n:ℝ)*p^2≤2*D →
      (∑ j∈Finset.range M,∑ c : InitialAdditionalEdgeTemplates n (j+1) v a b,
        ∑ w∈P.outcomes,P.weight w*
          actualPrefixInitialStoppedScore n α all g good T steps (j+1) v a b t₀ t₁ t₂ c w) ≤
        (12*D^3*p^5*5)*(4^6*(6:ℕ).factorial*Real.exp 1)^2*(1+2*D)^3960 := by
  have Dlarge : ∀ᶠ n : ℕ in atTop,65536≤lowerCommonD n := by
    have hη := sharedCutEta_lower_admissible
    have hN := (tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (show 0<2*sharedCutEta by linarith [hη.1])).eventually_ge_atTop 65536))
    filter_upwards [hN,eventually_ge_atTop (12:ℕ)] with n hn h12
    exact hn.trans (integer_cut_polynomial_corridor hη.1.le (by norm_num [sharedCutEta]) h12).2.2.1
  filter_upwards [eventually_actual_initial_host_core_score hα hThin,Dlarge,
    native_terminal_integer_bounds,eventually_ge_atTop (1:ℕ)] with n hH hD hNum hn
  intro all g good T cap steps M v a b t₀ t₁ t₂ m₀ δ ell hMass hδ hEll hTrack hCanon hSmall hCap P p D hDen
  let q := nativeTerminalDepth n
  let row := sharedUpperRows n
  have hn₀ : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hm₀ : 0<m₀ := by linarith only [hMass,Nat.cast_nonneg (α:=ℝ) steps]
  have hp : 0≤p := by unfold p paddedPrefixDensity; positivity
  have hBound := actual_initial_fixed_host_prefix_series hn₀.le hp hD
    (Nat.cast_nonneg (α:=ℝ) row) hNum.2.2.2.2.1 hDen M (q+1)
  refine le_trans ?_ hBound
  apply Finset.sum_le_sum
  intro j hj
  have hjM := Finset.mem_range.mp hj
  let L := j+1
  let A := InitialAdditionalEdgeTemplates n L v a b
  let f := actualPrefixInitialStoppedScore n α all g good T steps L v a b t₀ t₁ t₂
  let price := actualInitialSignedHostPrice L q row D
  have hPrice : 0≤price := actualInitialSignedHostPrice_nonneg L q row hD
  have hRHS :
      (n:ℝ)^j*((j:ℝ)+3)^2*p^(5+2*j)*price =
        ∑ k∈Finset.range (q+1),
          (n:ℝ)^j*((j:ℝ)+3)^2*p^(5+2*j)*
            (4*5^(j+1)*(3*((j:ℝ)+1)+2)*(3*(row:ℝ))^k)*
            (D^3*((j:ℝ)+(k:ℝ)+2)^3*((48*paidWindowMass D 1)^(j+k+1)/((j+k+1).factorial:ℝ))) := by
    unfold price L
    rw [actualInitialSignedHostPrice_expand,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  change (∑ c : A,∑ w∈P.outcomes,P.weight w*f c w)≤_
  refine le_trans ?_ (le_of_eq hRHS)
  by_cases hL : 2≤L
  · have hSize : 3+2*(L-1)+2≤cap := by dsimp [L]; omega
    have h := actual_prefix_weighted_initial_stopped_mass all g good cap steps hn₀ hMass hδ hEll
      hTrack hCanon hSmall n L v a b hL hSize f price hPrice
    have h0 (c : A) (w : PrefixTrace steps) (_hW : w∈P.outcomes) :
        bareSeed (host g) (fun w=>decide (traceGood good 0 g w)) (initial_extra_template_edges c) w=false →
        f c w=0 := by
      intro hz
      unfold f actualPrefixInitialStoppedScore
      simp [hz]
    have h1 (c : A) (w : PrefixTrace steps) (_hW : w∈P.outcomes) :
        bareSeed (host g) (fun w=>decide (traceGood good 0 g w)) (initial_extra_template_edges c) w=true →
        f c w≤price := by
      intro _
      unfold f actualPrefixInitialStoppedScore
      split
      · rename_i h
        exact hH h.2.2.2 c h.1 h.2.1 _ t₀ t₁ t₂
      · exact hPrice
    have h' := h h0 h1
    change _ ≤ ((n^(L-1)*(L+2)^2:ℕ):ℝ)*(p^(3+2*(L-1)+2)*price) at h'
    refine h'.trans_eq ?_
    dsimp only [L]
    rw [Nat.add_sub_cancel]
    push_cast
    rw [show 3+2*j+2=5+2*j by omega]
    ring
  · have hz (c : A) (w : PrefixTrace steps) : f c w=0 := by
      unfold f actualPrefixInitialStoppedScore
      simp [hL]
    simp only [hz,mul_zero,Finset.sum_const_zero]
    exact mul_nonneg (by positivity) hPrice

end
end JSP960.TrueFourCycle

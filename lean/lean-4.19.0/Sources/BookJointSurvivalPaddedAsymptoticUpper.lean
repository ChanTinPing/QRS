module

public import BookJointSurvivalPaddedTracker
@[expose] public section

/-! The actual original-rank asymptotic upper with the attainable
large-support spread gate. All relative errors are deterministic
bounds on one accepted-prefix tracker. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly JSP960.CodegreeDistinctOverlap
open JSP960.BookPrivateCavity Filter
open scoped Topology

set_option maxHeartbeats 900000 in
theorem eventually_padded_original_rank_upper
    (a : ℕ) (m D L B s N steps : ℕ → ℕ) (d δ P m₀ ell : ℕ → ℝ)
    (T : ℕ → Finset Offer) (g : ℕ → Graph) (good : ℕ → ℕ → Graph → Prop)
    {u β β' σ ε₀ A K θ : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hε₀ : 0 ≤ ε₀) (hθ : 0 < θ)
    (hGapN : σ*(normalWidthExp a:ℝ)+ε₀*(normalDensityExp a:ℝ) < β)
    (hGapC : σ*(cappedWidthExp a:ℝ)+ε₀*(cappedDensityExp a:ℝ) < β')
    (hGapZ : σ*2+ε₀ < β)
    (hTrack : ∀ᶠ n : ℕ in atTop,
      PaddedLoggedUpperTracker n (m n) a (D n) (L n) (B n) (N n) (steps n)
        u (d n) (δ n) (P n) (m₀ n) (ell n) (T n) (g n) (good n))
    (hWidth : ∀ᶠ n : ℕ in atTop, WidthConditions n (m n) a (D n) (B n) (s n) (N n)
      (bookPaddedDensity n (m n) a (D n) (steps n) (m₀ n) (δ n) (ell n))
      (bookPaddedTarget n (m n) a (D n) (steps n) (d n) (m₀ n) (δ n) (ell n))
      (bookPaddedEta n (m n) a (D n) (steps n) u (m₀ n) (δ n) (ell n)) β β' σ ε₀ A K θ)
    (hEtaM : Tendsto (fun n => (m n:ℝ)*
      bookPaddedEta n (m n) a (D n) (steps n) u (m₀ n) (δ n) (ell n)) atTop (𝓝 0))
    (εout : ℝ) (hOut : 0 < εout) :
    ∀ᶠ n : ℕ in atTop, ∀ F : Finset Edge, F.card ≤ m n →
      (∀ U, (within U F).card ≤ a*U.card) →
      prob (actualRankLaw (T n)) (seedHit (actualRankGate (T n) (steps n) (g n) (good n))
        (actualRankTerminal (T n) (g n)) F) ≤ (1+εout)*((Real.sqrt (2*(n:ℝ)))⁻¹)^F.card := by
  have hF := eventually_padded_actual_finite_input a m D L B N steps d δ P m₀ ell T g good hu hu₁ hTrack
  have hh := eventually_all_numeric_ledgers_nominal a m D B s N
    (fun n => bookPaddedDensity n (m n) a (D n) (steps n) (m₀ n) (δ n) (ell n))
    (fun n => bookPaddedTarget n (m n) a (D n) (steps n) (d n) (m₀ n) (δ n) (ell n))
    (fun n => bookPaddedEta n (m n) a (D n) (steps n) u (m₀ n) (δ n) (ell n))
    (fun _ => 1) hA hK hε₀ hθ hGapN hGapC hGapZ hWidth tendsto_const_nhds
    (Eventually.of_forall fun _ => zero_le_one) hEtaM εout hOut
  filter_upwards [hF,hh] with n hA hB
  intro F hTop hS
  by_cases hF0 : 0 < F.card
  · exact hB F.card hF0 hTop _ (hA F hF0 hTop hS)
  · have hFz : F.card = 0 := by omega
    rw [hFz,pow_zero,mul_one]
    let Q := actualRankLaw (T n)
    let p := seedHit (actualRankGate (T n) (steps n) (g n) (good n))
        (actualRankTerminal (T n) (g n)) F
    have hp : prob Q p ≤ 1 := by
      unfold prob
      rw [← Q.total]
      refine Finset.sum_le_sum fun x hx => ?_
      have h : bit (p x) ≤ 1 := by cases p x <;> simp [bit]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h (Q.weight_nonneg x hx)
    exact hp.trans (by linarith)

theorem sparse_book_count_from_common_rank
    (T : Finset Offer) (steps : ℕ) (g : Graph) (good : ℕ → Graph → Prop)
    (U : Finset ℕ) (k : ℕ) (p d eta : ℝ)
    (hL : ∀ b ∈ allSecondBooks U k, (1-d)*p^(2*k) ≤
      prob (actualRankLaw T) (fun r =>
        graphBookHit (actualRankGate T steps g good) (actualRankTerminal T g) r b))
    (hU : ∀ F : Finset Edge, F.card ≤ 4*k → (∀ A, (within A F).card ≤ 4*A.card) →
      prob (actualRankLaw T) (seedHit (actualRankGate T steps g good) (actualRankTerminal T g) F) ≤
        (1+eta)*p^F.card) :
    RelativeBookSurvival (actualRankLaw T) U k
      (graphBookHit (actualRankGate T steps g good) (actualRankTerminal T g)) p d eta (1+eta) :=
  original_rank_to_RelativeBookSurvival T steps g good U k p d eta hL hU

end JSP960.BookJointSurvival.Timeline


module

public import BookJointSurvivalCommonWidth
@[expose] public section

/-! Actual original-rank two-book upper through the common stopped
tracked prefix, then the relative-survival input of the maximum
codegree moment theorem. The lower survival input is intentionally
separate. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly JSP960.CodegreeDistinctOverlap JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.JointRankLaw JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.SpreadFromGuard
open JSP960.BookPrivateCavity
open Filter Set
open scoped Topology BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq _
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

abbrev ActualRank (T : Finset Offer) :=
  Fin (Fintype.card (OfferType T.toList)) ≃ OfferType T.toList

noncomputable def actualRankLaw (T : Finset Offer) : OutcomeLaw (ActualRank T) :=
  rankOutcomeLaw (Fintype.equivFin (OfferType T.toList)).symm

noncomputable def actualRankTerminal (T : Finset Offer) (g : Graph) (r : ActualRank T) : Graph :=
  terminalGraph g Subtype.val r

noncomputable def actualRankGate (T : Finset Offer) (steps : ℕ) (g : Graph)
    (good : ℕ → Graph → Prop) (r : ActualRank T) : Bool :=
  decide (traceGood good 0 g (acceptedTrace steps (scan g (rankList r)).2))

structure LoggedUpperTracker (n m a D L B N steps : ℕ) (u d δ P m₀ Ymin ε : ℝ)
    (T : Finset Offer) (g : Graph) (good : ℕ → Graph → Prop) : Prop where
  hNodup : g.Nodup
  hD : 0 < D
  hB : 0 < B
  hDB : D ≤ L+1
  hd_lo : (n:ℝ)^u ≤ d
  hd_hi : d ≤ n
  hδ₀ : 0 ≤ δ
  hδ : δ ≤ (n:ℝ)^(-u)
  hP₀ : 0 ≤ P
  hP : P ≤ (n:ℝ)^(u/16)
  hPaid : ((m^2+allowedRetainedBudget m a:ℕ):ℝ) ≤ (n:ℝ)^(u/4)
  hCut : 8*Real.exp 1*d ≤ D
  hm : 0 < m₀-3*(steps:ℝ)
  hY : 0 < Ymin
  hE₀ : 0 ≤ ε
  hE : spreadLoss (bookSupportCap m a D) Ymin ε ≤ 1
  hTrack : ∀ i G, good i G → G.Nodup ∧ (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
    ∃ Y : ℝ, Ymin ≤ Y ∧ ∀ e ∈ G, (1-ε)*Y ≤ ((trackingWedges T G e).card:ℝ) ∧
      ((trackingWedges T G e).card:ℝ) ≤ (1+ε)*Y
  hLabel : ∀ e ∈ g.toFinset, e.1 < e.2 ∧ e.2 < n
  hBase : ∀ G, good steps G →
    (liveProposals T G).card ≤ N ∧
    (∀ e : Edge, (incidence (liveProposals T G) e).card ≤ B) ∧
    (∀ t ∈ Icc 0 (normalizedFinalTime d),
      ‖NormedSpace.exp ((-t) • physicalTransition G (liveProposals T G)
        (fun _v hv => (Finset.mem_filter.mp hv).2) d)‖ ≤ P) ∧
    (∀ e : CutEdge G, |((incidence (liveProposals T G) e.1).card:ℝ)-d| ≤ δ*d)

private theorem retainedBudget_mono {r m : ℕ} (hr : r ≤ m) (a : ℕ) :
    allowedRetainedBudget r a ≤ allowedRetainedBudget m a := by
  unfold allowedRetainedBudget
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hr _))) _

set_option maxHeartbeats 950000 in
theorem eventually_actual_rank_finite_input
    (a : ℕ) (m D L B N steps : ℕ → ℕ) (d δ P m₀ Ymin ε : ℕ → ℝ)
    (T : ℕ → Finset Offer) (g : ℕ → Graph) (good : ℕ → ℕ → Graph → Prop)
    {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1)
    (hTrack : ∀ᶠ n : ℕ in atTop,
      LoggedUpperTracker n (m n) a (D n) (L n) (B n) (N n) (steps n) u (d n) (δ n) (P n) (m₀ n) (Ymin n) (ε n)
        (T n) (g n) (good n)) :
    ∀ᶠ n : ℕ in atTop, ∀ F : Finset Edge, 0 < F.card → F.card ≤ m n →
      (∀ U, (within U F).card ≤ a*U.card) →
      prob (actualRankLaw (T n)) (seedHit (actualRankGate (T n) (steps n) (g n) (good n))
        (actualRankTerminal (T n) (g n)) F) ≤
        actualFiniteLedger n F.card a (D n) (B n) (N n)
          (uniformSpreadMultiplier (bookSupportCap (m n) a (D n)) (steps n) (Ymin n) (ε n) (m₀ n))
          ((m₀ n-3*(steps n:ℝ))/m₀ n) (d n) (3*(n:ℝ)^(-u/4)) := by
  have hh := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually
    (eventual_real_rank_two_book_finite_from_tracker hu hu₁)
  filter_upwards [hTrack,hh,eventually_ge_atTop (1:ℕ)] with n h hF n1
  intro F hPos hTop hSparse
  have hCap := bookSupportCap_mono hTop a (D n)
  have hRow : ((F.card^2+allowedRetainedBudget F.card a:ℕ):ℝ) ≤ (n:ℝ)^(u/4) := by
    refine le_trans ?_ h.hPaid
    exact_mod_cast (Nat.add_le_add (Nat.pow_le_pow_left hTop 2) (retainedBudget_mono hTop a))
  have hSmall := (spreadLoss_mono_cap hCap h.hY).trans h.hE
  have hb := hF (T n) (steps n) (g n) h.hNodup (good n) F hPos n a (D n) (L n) (B n) (N n)
    (d n) (δ n) (P n) (m₀ n) (Ymin n) (ε n) h.hD h.hB h.hDB h.hd_lo h.hd_hi h.hδ₀ h.hδ h.hP₀
    h.hP hRow h.hCut h.hm h.hY h.hE₀ hSmall h.hTrack h.hLabel hSparse h.hBase
    ((Fintype.equivFin (OfferType (T n).toList)).symm)
  have hd : 0 < d n := (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _).trans_le h.hd_lo
  have hp : 0 ≤ (m₀ n-3*(steps n:ℝ))/m₀ n := div_nonneg h.hm.le
    (by have hh := h.hm; linarith [Nat.cast_nonneg (α:=ℝ) (steps n)])
  have hη : 0 ≤ 3*(n:ℝ)^(-u/4) := by positivity
  have hC := uniformSpreadMultiplier_mono_cap hCap (steps n) h.hY h.hE₀ h.hm
  exact hb.trans (actualFiniteLedger_mono_C n F.card a (D n) (B n) (N n) hC hp hd hη)

private theorem outcome_prob_at_most_one {X : Type*} (Q : OutcomeLaw X) (P : X → Bool) :
    prob Q P ≤ 1 := by
  unfold prob
  rw [← Q.total]
  refine Finset.sum_le_sum fun x hx => ?_
  have h : bit (P x) ≤ 1 := by cases P x <;> simp [bit]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (Q.weight_nonneg x hx)

set_option maxHeartbeats 950000 in
theorem eventually_actual_original_rank_upper
    (a : ℕ) (m D L B s N steps : ℕ → ℕ) (d δ P m₀ Ymin ε : ℕ → ℝ)
    (T : ℕ → Finset Offer) (g : ℕ → Graph) (good : ℕ → ℕ → Graph → Prop)
    {u β β' σ ε₀ A K θ : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hε₀ : 0 ≤ ε₀) (hθ : 0 < θ)
    (hGapN : σ*(normalWidthExp a:ℝ)+ε₀*(normalDensityExp a:ℝ) < β)
    (hGapC : σ*(cappedWidthExp a:ℝ)+ε₀*(cappedDensityExp a:ℝ) < β')
    (hGapZ : σ*2+ε₀ < β)
    (hTrack : ∀ᶠ n : ℕ in atTop,
      LoggedUpperTracker n (m n) a (D n) (L n) (B n) (N n) (steps n) u (d n) (δ n) (P n) (m₀ n) (Ymin n) (ε n)
        (T n) (g n) (good n))
    (hWidth : ∀ᶠ n : ℕ in atTop, WidthConditions n (m n) a (D n) (B n) (s n) (N n)
      ((m₀ n-3*(steps n:ℝ))/m₀ n) (d n) (3*(n:ℝ)^(-u/4)) β β' σ ε₀ A K θ)
    (hC : Tendsto (fun n : ℕ => uniformSpreadMultiplier (bookSupportCap (m n) a (D n)) (steps n)
      (Ymin n) (ε n) (m₀ n)) atTop (𝓝 1))
    (hEtaM : Tendsto (fun n => (m n:ℝ)*(3*(n:ℝ)^(-u/4))) atTop (𝓝 0))
    (εout : ℝ) (hOut : 0 < εout) :
    ∀ᶠ n : ℕ in atTop, ∀ F : Finset Edge, F.card ≤ m n →
      (∀ U, (within U F).card ≤ a*U.card) →
      prob (actualRankLaw (T n)) (seedHit (actualRankGate (T n) (steps n) (g n) (good n))
        (actualRankTerminal (T n) (g n)) F) ≤ (1+εout)*((Real.sqrt (2*(n:ℝ)))⁻¹)^F.card := by
  have hF := eventually_actual_rank_finite_input a m D L B N steps d δ P m₀ Ymin ε T g good hu hu₁ hTrack
  have hh := eventually_all_numeric_ledgers_nominal a m D B s N (fun n => (m₀ n-3*(steps n:ℝ))/m₀ n) d
    (fun n => 3*(n:ℝ)^(-u/4))
    (fun n => uniformSpreadMultiplier (bookSupportCap (m n) a (D n)) (steps n) (Ymin n) (ε n) (m₀ n))
    hA hK hε₀ hθ hGapN hGapC hGapZ hWidth hC (Eventually.of_forall fun _ => Real.exp_nonneg _) hEtaM εout hOut
  filter_upwards [hF,hh] with n hA hB
  intro F hTop hS
  by_cases hF0 : 0 < F.card
  · exact hB F.card hF0 hTop _ (hA F hF0 hTop hS)
  · have hFz : F.card = 0 := by omega
    rw [hFz,pow_zero,mul_one]
    exact (outcome_prob_at_most_one _ _).trans (by linarith)

theorem original_rank_to_RelativeBookSurvival
    (T : Finset Offer) (steps : ℕ) (g : Graph) (good : ℕ → Graph → Prop)
    (U : Finset ℕ) (k : ℕ) (p d eta : ℝ)
    (hLower : ∀ b ∈ allSecondBooks U k, (1-d)*p^(2*k) ≤
      prob (actualRankLaw T) (fun r =>
        graphBookHit (actualRankGate T steps g good) (actualRankTerminal T g) r b))
    (hUpper : ∀ F : Finset Edge, F.card ≤ 4*k → (∀ A, (within A F).card ≤ 4*A.card) →
      prob (actualRankLaw T) (seedHit (actualRankGate T steps g good) (actualRankTerminal T g) F) ≤
        (1+eta)*p^F.card) :
    RelativeBookSurvival (actualRankLaw T) U k
      (graphBookHit (actualRankGate T steps g good) (actualRankTerminal T g)) p d eta (1+eta) :=
  relative_book_survival_of_uniform_seeds _ _ _ _ _ _ _ _ hLower hUpper

end JSP960.BookJointSurvival.Timeline


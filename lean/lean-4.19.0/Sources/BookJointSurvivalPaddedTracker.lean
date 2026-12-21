module

public import BookJointSurvivalPaddedCalibration
@[expose] public section

/-! Replace the coarse-support prefix application by the feasible
phase-calibrated induced-set application in the original-rank proof. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.BookPrivateCavity
open Filter Set
open scoped Topology BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq _
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

noncomputable def prefixPadding (n m a D steps : ℕ) (m₀ δ ell : ℝ) : ℝ :=
  Real.exp (paddedSpreadExponent (bookSupportCap m a D) steps n m₀ δ ell)

noncomputable def bookPaddedDensity (n m a D steps : ℕ) (m₀ δ ell : ℝ) : ℝ :=
  paddedPrefixDensity (bookSupportCap m a D) steps n m₀ δ ell

noncomputable def bookPaddedTarget (n m a D steps : ℕ) (d m₀ δ ell : ℝ) : ℝ :=
  (prefixPadding n m a D steps m₀ δ ell)^2*d

noncomputable def bookPaddedEta (n m a D steps : ℕ) (u m₀ δ ell : ℝ) : ℝ :=
  paddedCavityError (3*(n:ℝ)^(-u/4)) (prefixPadding n m a D steps m₀ δ ell)

structure PaddedLoggedUpperTracker (n m a D L B N steps : ℕ) (u d δ P m₀ ell : ℝ)
    (T : Finset Offer) (g : Graph) (good : ℕ → Graph → Prop) : Prop where
  hNodup : g.Nodup
  hD : 0 < D
  hB : 0 < B
  hDL : D ≤ L+1
  hdlo : (n:ℝ)^u ≤ d
  hdhi : d ≤ n
  hδ₀ : 0 ≤ δ
  hδ : δ ≤ (n:ℝ)^(-u)
  hP₀ : 0 ≤ P
  hP : P ≤ (n:ℝ)^(u/16)
  hPaid : ((m^2+allowedRetainedBudget m a:ℕ):ℝ) ≤ (n:ℝ)^(u/4)
  hCut : 8*Real.exp 1*d ≤ D
  hm : 0 < m₀-3*(steps:ℝ)
  hCal : d = (n:ℝ)*((m₀-3*(steps:ℝ))/m₀)^2
  hEll : 0 ≤ ell
  hESmall : inducedSpreadLoss (bookSupportCap m a D) n ((m₀-3*(steps:ℝ))/m₀) δ ell ≤ 1
  hTrack : InducedSpreadTracker T good (bookSupportCap m a D) steps n m₀ δ ell
  hLabel : ∀ e ∈ g.toFinset, e.1 < e.2 ∧ e.2 < n
  hBase : ∀ G, good steps G →
    (liveProposals T G).card ≤ N ∧
    (∀ e : Edge, (incidence (liveProposals T G) e).card ≤ B) ∧
    (∀ t ∈ Icc 0 (normalizedFinalTime d),
      ‖NormedSpace.exp ((-t) • physicalTransition G (liveProposals T G)
        (fun _v hv => (Finset.mem_filter.mp hv).2) d)‖ ≤ P) ∧
    (∀ e : CutEdge G, |((incidence (liveProposals T G) e.1).card:ℝ)-d| ≤ δ*d)

theorem bookPadded_calibration (n m a D step : ℕ) (m₀ d δ ell : ℝ)
    (h : d = (n:ℝ)*((m₀-3*(step:ℝ))/m₀)^2) :
    bookPaddedTarget n m a D step d m₀ δ ell =
      (n:ℝ)*(bookPaddedDensity n m a D step m₀ δ ell)^2 := by
  unfold bookPaddedTarget bookPaddedDensity paddedPrefixDensity prefixPadding
  exact padded_density_calibration h

private theorem paidBudget_mono {r m : ℕ} (hr : r ≤ m) (a : ℕ) :
    r^2+allowedRetainedBudget r a ≤ m^2+allowedRetainedBudget m a := by
  apply Nat.add_le_add (Nat.pow_le_pow_left hr 2)
  unfold allowedRetainedBudget
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hr _))) _

set_option maxHeartbeats 1000000 in
theorem eventually_padded_actual_finite_input
    (a : ℕ) (m D L B N steps : ℕ → ℕ) (d δ P m₀ ell : ℕ → ℝ)
    (T : ℕ → Finset Offer) (g : ℕ → Graph) (good : ℕ → ℕ → Graph → Prop)
    {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1)
    (hTrack : ∀ᶠ n : ℕ in atTop,
      PaddedLoggedUpperTracker n (m n) a (D n) (L n) (B n) (N n) (steps n)
        u (d n) (δ n) (P n) (m₀ n) (ell n) (T n) (g n) (good n)) :
    ∀ᶠ n : ℕ in atTop, ∀ F : Finset Edge, 0 < F.card → F.card ≤ m n →
      (∀ U, (within U F).card ≤ a*U.card) →
      prob (actualRankLaw (T n)) (seedHit (actualRankGate (T n) (steps n) (g n) (good n))
        (actualRankTerminal (T n) (g n)) F) ≤
        actualFiniteLedger n F.card a (D n) (B n) (N n) 1
          (bookPaddedDensity n (m n) a (D n) (steps n) (m₀ n) (δ n) (ell n))
          (bookPaddedTarget n (m n) a (D n) (steps n) (d n) (m₀ n) (δ n) (ell n))
          (bookPaddedEta n (m n) a (D n) (steps n) u (m₀ n) (δ n) (ell n)) := by
  classical
  have hh := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually
    (physical_calibration_from_base hu hu₁)
  filter_upwards [hTrack,hh,eventually_ge_atTop (1:ℕ)] with n h hPhys hn1
  intro F hF hFm hSparse
  let ww := bookSupportCap (m n) a (D n)
  let s := prefixPadding n (m n) a (D n) (steps n) (m₀ n) (δ n) (ell n)
  let p := bookPaddedDensity n (m n) a (D n) (steps n) (m₀ n) (δ n) (ell n)
  let d' := s^2*d n
  let η := 3*(n:ℝ)^(-u/4)
  let η' := paddedCavityError η s
  let ok : PrefixTrace (steps n) → Bool := fun w => decide (traceGood (good n) 0 (g n) w)
  let os := prefixEnabled (T n) (g n) F (steps := steps n)
  let Q := prefixLaw (T n) (steps n) (g n)
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < d n := (Real.rpow_pos_of_pos hn _).trans_le h.hdlo
  have hη : 0 ≤ η := by unfold η; positivity
  have hs : 1 ≤ s := by
    have hξ := paddedSpreadExponent_nonneg ww (steps n) hn h.hm h.hδ₀ h.hEll
    unfold s prefixPadding
    exact Real.one_le_exp hξ
  have hs₀ : 0 < s := by linarith
  have he : 0 ≤ η' := paddedCavityError_nonneg hη hs
  have hdp : 0 < d' := by unfold d'; positivity
  have hm : 0 < m₀ n := by have hm := h.hm; linarith [Nat.cast_nonneg (α:=ℝ) (steps n)]
  have hp : 0 ≤ p := mul_nonneg (div_nonneg h.hm.le hm.le) hs₀.le
  have hLocal (w : PrefixTrace (steps n)) (hw : ok w = true) :
      BannedPrivateUpper (host (g n) w) (os w) (L n) (D n) d' η' (allowedRetainedBudget F.card a) ∧
        ∀ f : F ⊆ (host (g n) w).toFinset, SeedPrivateUpper f (os w) (L n) (D n) d' η' := by
    have ht : traceGood (good n) 0 (g n) w := decide_eq_true_eq.mp hw
    have hG : good n (steps n) (host (g n) w) := by
      simpa only [zero_add] using traceGood_final_guard (good n) 0 (g n) w ht
    obtain ⟨_,_,hOp,hInc⟩ := h.hBase _ hG
    have hPaid : ((F.card^2+allowedRetainedBudget F.card a:ℕ):ℝ) ≤ (n:ℝ)^(u/4) :=
      ((Nat.cast_le (α := ℝ)).mpr (paidBudget_mono hFm a)).trans h.hPaid
    obtain ⟨hPrivate,hRoot⟩ := hPhys (host (g n) w) (liveProposals (T n) (host (g n) w))
      (fun _ hv => (Finset.mem_filter.mp hv).2) F (allowedRetainedBudget F.card a) (D n) (L n)
      (d n) (δ n) (P n) h.hdlo h.hdhi h.hδ₀ h.hδ h.hP₀ h.hP hPaid h.hCut h.hDL hOp hInc
    exact ⟨hPrivate.padded hd.le hη hs,fun f => (hRoot f).padded hd.le hη hs⟩
  have hOS (w : PrefixTrace (steps n)) : (os w).toFinset ⊆ liveProposals (T n) (host (g n) w) :=
    fun _ ht => Finset.mem_toList.mp (List.mem_filter.mp (List.mem_toFinset.mp ht)).1
  have htX : ∀ (w : PrefixTrace (steps n)) e, e ∈ (host (g n) w).toFinset → e.1 < e.2 ∧ e.2 < n :=
    fun w e he => h.hLabel e (List.mem_toFinset.mpr (host_subset (g n) w e (List.mem_toFinset.mp he)))
  refine (original_rank_seed_le_physical (T n) (steps n) (g n) h.hNodup ok F
    ((Fintype.equivFin (OfferType (T n).toList)).symm)).trans ?_
  refine finite_two_book_physical_upper Q (host (g n)) os ok F hF n a (D n) (L n) (B n) (N n)
    h.hD h.hB h.hDL hdp he zero_le_one hp (prefixEnabled_eligible (T n) (g n) F)
    (prefixEnabled_kept (T n) (g n) F)
    (fun w _ => ⟨host_nodup (g n) h.hNodup w,prefixEnabled_nodup (T n) (g n) F w⟩)
    (fun w _ _ e he => (htX w e he).1) (fun w _ _ e he => (htX w e he).2) hSparse ?_ ?_
    (fun w _ hw => (hLocal w hw).2)
    (fun w _ hw => (hLocal w hw).1.mono ?_) (fun w _ hw => (hLocal w hw).1)
  · intro E hE
    have hB := prefix_induced_spread_padded (T n) (g n) (good n) ww (steps n) hn
      h.hm h.hδ₀ h.hEll h.hTrack (fun e he => (h.hLabel e he).1) h.hESmall E
      (hE.trans (bookSupportCap_mono hFm a (D n)))
    simpa only [one_mul, Q, ok, bookPaddedDensity, ww] using hB
  · intro w _ hw
    have hGood : ok w = true := by
      simp only [bareSeed,Bool.and_eq_true] at hw
      exact hw.1
    have hG : good n (steps n) (host (g n) w) := by
      simpa only [zero_add] using traceGood_final_guard (good n) 0 (g n) w (decide_eq_true_eq.mp hGood)
    obtain ⟨hN,hInc,_,_⟩ := h.hBase _ hG
    exact ⟨(Finset.card_le_card (hOS w)).trans hN,
      fun e => (Finset.card_le_card (Finset.filter_subset_filter _ (hOS w))).trans (hInc e)⟩
  · unfold allowedRetainedBudget
    apply Nat.add_le_add_left
    rw [show 2*((2*a+15)*(F.card+1))=(4*a+30)*(F.card+1) by ring]
    exact Nat.mul_le_mul (by omega) (by omega)

end JSP960.BookJointSurvival.Timeline


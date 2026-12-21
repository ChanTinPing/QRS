module

public import BookJointSurvivalPrefixGuard
@[expose] public section

/-! End-to-end finite *real* upper input from a single stopped tracker.
Its only graph-control assumptions are common prefix tracking and full
pre-ban physical incidence quantities on that same tracked host. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.CodegreeMomentAssembly
open JSP960.RemovalTerminalLaw JSP960.BookSingleSurvival.Catalog JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.BookSingleSurvival.SpreadFromGuard
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable local instance : DecidableEq Offer := Classical.decEq _
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

def allowedRetainedBudget (r a : ℕ) : ℕ := 2+2*((2*a+15)*(r+1))

theorem BannedPrivateUpper.mono {g : Graph} {os : List Offer} {D B : ℕ}
    {d eta : ℝ} {J K : ℕ} (h : BannedPrivateUpper g os B D d eta J)
    (hk : K ≤ J) : BannedPrivateUpper g os B D d eta K := by
  intro ban hban
  exact h ban (fun e he => (hban e he).trans hk)

theorem traceGood_final_guard (good : ℕ → Graph → Prop) {s : ℕ}
    (i : ℕ) (g : Graph) (w : PrefixTrace s) (h : traceGood good i g w) :
    good (i+s) (host g w) := by
  induction s generalizing g i with
  | zero => exact h
  | succ s ih =>
    have H : good (i+1+s) (host (PrefixMixture.advance g w.1) w.2) := ih (i+1) _ w.2 h.2.2
    change good (i+(s+1)) (host (PrefixMixture.advance g w.1) w.2)
    rw [← show i+1+s=i+(s+1) by omega]
    exact H

set_option maxHeartbeats 950000 in
theorem eventual_real_rank_two_book_finite_from_tracker {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (T : Finset Offer) (steps : ℕ) (g : Graph) (_hg : g.Nodup) (good : ℕ → Graph → Prop)
        (F : Finset Edge) (_hF : 0 < F.card)
        (n a D L B N : ℕ) (d δ P m₀ Ymin ε : ℝ),
      (0 < D) → (0 < B) → (D ≤ L+1) →
      x^u ≤ d → d ≤ x → 0 ≤ δ → δ ≤ x^(-u) → 0 ≤ P → P ≤ x^(u/16) →
      ((F.card^2+allowedRetainedBudget F.card a:ℕ):ℝ) ≤ x^(u/4) →
      8*Real.exp 1*d ≤ D →
      0 < m₀-3*(steps:ℝ) → 0 < Ymin → 0 ≤ ε →
      spreadLoss (bookSupportCap F.card a D) Ymin ε ≤ 1 →
      (∀ i G, good i G → G.Nodup ∧ (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
        ∃ Y : ℝ, Ymin ≤ Y ∧
          ∀ e ∈ G,
            (1-ε)*Y ≤ ((trackingWedges T G e).card:ℝ) ∧
            ((trackingWedges T G e).card:ℝ) ≤ (1+ε)*Y) →
      (∀ e ∈ g.toFinset, e.1 < e.2 ∧ e.2 < n) →
      (∀ U, (within U F).card ≤ a*U.card) →
      (∀ G, good steps G →
        (liveProposals T G).card ≤ N ∧
        (∀ e : Edge, (incidence (liveProposals T G) e).card ≤ B) ∧
        (∀ t ∈ Icc 0 (normalizedFinalTime d),
          ‖NormedSpace.exp ((-t) • physicalTransition G (liveProposals T G)
            (fun _v hv => (Finset.mem_filter.mp hv).2) d)‖ ≤ P) ∧
        (∀ e : CutEdge G, |((incidence (liveProposals T G) e.1).card:ℝ)-d| ≤ δ*d)) →
      ∀ {m : ℕ} (e : Fin m ≃ OfferType T.toList),
      let C := uniformSpreadMultiplier (bookSupportCap F.card a D) steps Ymin ε m₀
      let p := (m₀-3*(steps:ℝ))/m₀
      let eta := 3*x^(-u/4)
      prob (rankOutcomeLaw e) (fun r =>
        seedHit (fun w => decide (traceGood good 0 g w)) (fun _ => terminalGraph g Subtype.val r) F
          (JSP960.BookSingleSurvival.JointRankLaw.acceptedTrace steps
            (scan g (JSP960.BookSingleSurvival.RankPermutation.rankList r)).2)) ≤
      C*p^F.card*((1+eta)*benchmark d 1)^F.card +
      (∑ z : NormalID n F.card a D, (C*p^normalSize z)*normalPrice d eta z) +
      (∑ z : CappedID n F.card a D (F.card+1), (C*p^cappedSize z)*cappedPrice d eta z) +
      C*p^(F.card+(F.card+1))*(2*(F.card:ℝ))^(2*(F.card+1)) +
      C*p^F.card*((N:ℝ)*(3*(B:ℝ))^D/(D.factorial:ℝ)) := by
  classical
  filter_upwards [physical_calibration_from_base hu hu₁,eventually_ge_atTop (1:ℝ)] with x hx hx0
  intro T steps g hg good F hF n a D L B N d δ P m₀ Ymin ε hD hB hDB hlo hhi hδ₀ hδ hP₀ hP hPaid
    hCut hm hY hE₀ hE hTrack hLabel hSparse hBase m e C p eta
  let ok : PrefixTrace steps → Bool := fun w => decide (traceGood good 0 g w)
  let os := prefixEnabled T g F (steps := steps)
  let Q := prefixLaw T steps g
  have hLocal (w : PrefixTrace steps) (h : ok w = true) :
      BannedPrivateUpper (host g w) (os w) L D d eta (allowedRetainedBudget F.card a) ∧
      ∀ f : F ⊆ (host g w).toFinset, SeedPrivateUpper f (os w) L D d eta := by
    have ht : traceGood good 0 g w := decide_eq_true_eq.mp h
    have hG : good steps (host g w) := by simpa only [zero_add] using traceGood_final_guard good 0 g w ht
    obtain ⟨_,_,hO,hInc⟩ := hBase (host g w) hG
    exact hx (host g w) (liveProposals T (host g w)) (fun _ h => (Finset.mem_filter.mp h).2)
      F (allowedRetainedBudget F.card a) D L d δ P hlo hhi hδ₀ hδ hP₀ hP hPaid hCut hDB hO hInc
  have hC : 0 ≤ C := Real.exp_nonneg _
  have hd : 0 < d := (Real.rpow_pos_of_pos (by linarith) _).trans_le hlo
  have he : 0 ≤ eta := by unfold eta; positivity
  have hp : 0 ≤ p := div_nonneg hm.le (by linarith [Nat.cast_nonneg (α:=ℝ) steps])
  have hOS : ∀ w, (os w).toFinset ⊆ liveProposals T (host g w) := by
    intro w t ht
    exact Finset.mem_toList.mp (List.mem_filter.mp (List.mem_toFinset.mp ht)).1
  refine (original_rank_seed_le_physical T steps g hg ok F e).trans
    (finite_two_book_physical_upper Q (host g) os ok F hF n a D L B N hD hB hDB hd he hC hp
      (prefixEnabled_eligible T g F) (prefixEnabled_kept T g F)
      (fun w _ => ⟨host_nodup g hg w,prefixEnabled_nodup T g F w⟩)
      (fun w _ _ e he => (hLabel e (List.mem_toFinset.mpr (host_subset g w e (List.mem_toFinset.mp he)))).1)
      (fun w _ _ e he => (hLabel e (List.mem_toFinset.mpr (host_subset g w e (List.mem_toFinset.mp he)))).2)
      hSparse (prefix_tracking_to_code_spread T good g (bookSupportCap F.card a D) steps m₀ Ymin ε
        hm hY hE₀ hE hTrack) ?_ (fun w _ h => (hLocal w h).2)
      (fun w _ h => (hLocal w h).1.mono ?_) (fun w _ h => (hLocal w h).1))
  · intro w _ h
    have ht : traceGood good 0 g w := by
      have h' : ok w = true := by
        simp only [bareSeed,Bool.and_eq_true] at h
        exact h.1
      exact decide_eq_true_eq.mp h'
    have hG : good steps (host g w) := by simpa only [zero_add] using traceGood_final_guard good 0 g w ht
    obtain ⟨hN,hI,_,_⟩ := hBase _ hG
    refine ⟨(Finset.card_le_card (hOS w)).trans hN,fun e => ?_⟩
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (hOS w))).trans (hI e)
  · unfold allowedRetainedBudget
    apply Nat.add_le_add_left
    rw [show 2*((2*a+15)*(F.card+1))=(4*a+30)*(F.card+1) by ring]
    exact Nat.mul_le_mul (by omega) (by omega)

end JSP960.BookJointSurvival.Timeline


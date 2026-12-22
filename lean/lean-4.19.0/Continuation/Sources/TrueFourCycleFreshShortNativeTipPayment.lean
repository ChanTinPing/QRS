module

public import TrueFourCycleFreshShortNativeAttachedRoster
public import TrueFourCycleIndependentOffFreshNativeTipCount
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalDegreeAdaptive JSP960.TerminalInvariants
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_fresh_short_guarded_host_mono_at_terminal
    (T : Finset Offer) (good : ℕ→Graph→Prop) (f b : Graph→ℝ)
    (j m : ℕ) (G : Graph) (h : ∀ g,good (j+m) g→f g≤b g) :
    guardedHostMean T good f m j G≤guardedHostMean T good b m j G := by
  induction m generalizing j G with
  | zero =>
    by_cases hg : good j G
    · simp only [guardedHostMean,ite_eq_left hg]
      exact h G (by simpa only [Nat.add_zero] using hg)
    · simp [guardedHostMean,hg]
  | succ m ih =>
    by_cases hg : good j G
    · simp only [guardedHostMean,ite_eq_left hg]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (α:=ℝ) (liveProposals T G).card)
      apply Finset.sum_le_sum
      intro t _
      apply ih
      intro g hgood
      exact h g (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hgood)
    · simp [guardedHostMean,hg]

theorem off_fresh_short_native_tip_row_upper (N i : ℕ) (G : Graph)
    (H : offDeepWheelGood N i G) (a v : ℕ)
    (hF : canonicalEdge a v ∈ G.toFinset) (F : Finset ℕ) :
    (((offFreshActualTipOffers (liveProposals (physicalCompleteOffers N) G) a v F).card):ℝ) ≤
      (1+(N:ℝ)^(-offDeepA))*wheelCutDensity N (lowerCommonM₀ N) i := by
  let T := liveProposals (physicalCompleteOffers N) G
  have hSub := (off_fresh_actual_tip_forbidden_card T a v F).1
  have hR : offFreshIncidentOffers T a v=edgeHitChoices T (canonicalEdge a v) := by
    ext τ
    simp [offFreshIncidentOffers,edgeHitChoices]
  have hA := (abs_le.mp (H.1.1.2.2 _ hF)).2
  have hCast : (((offFreshActualTipOffers T a v F).card):ℝ) ≤
      ((offFreshIncidentOffers T a v).card:ℝ) := by exact_mod_cast hSub
  rw [hR] at hCast
  exact hCast.trans (by nlinarith only [hA])

/-- The off list is a function of its actual state, not an independent
copy of the seed. We bound it only on that same good terminal state. -/
theorem off_fresh_short_native_tip_after_seed {X : Type*} (N i : ℕ)
    (R : Finset X) (S : X→Finset Edge) (a v : X→ℕ) (F : X→Finset ℕ)
    (hFocus : ∀ x∈R, canonicalEdge (a x) (v x)∈S x) :
    let T := physicalCompleteOffers N
    let good := offDeepWheelGood N
    let C := (1+(N:ℝ)^(-offDeepA))*wheelCutDensity N (lowerCommonM₀ N) i
    let f (G : Graph) := ∑ x∈R, hostSeedIndicator (S x) G *
      ((offFreshActualTipOffers (liveProposals T G) (a x) (v x) (F x)).card:ℝ)
    guardedHostMean T good f i 0 (physicalCompleteGraph N) ≤
      C*guardedHostMean T good (fun G=>∑ x∈R, hostSeedIndicator (S x) G)
        i 0 (physicalCompleteGraph N) := by
  intro T good C f
  rw [←guardedHostMean_mul]
  apply off_fresh_short_guarded_host_mono_at_terminal
  intro G hG
  have hActual : offDeepWheelGood N i G := by simpa [good] using hG
  unfold f
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hs : ∀ e∈S x,e∈G
  · have hE : canonicalEdge (a x) (v x)∈G.toFinset := List.mem_toFinset.mpr (hs _ (hFocus x hx))
    simp only [hostSeedIndicator,ite_eq_left hs,one_mul,mul_one]
    exact off_fresh_short_native_tip_row_upper N i G hActual (a x) (v x) hE (F x)
  · simp only [hostSeedIndicator,ite_eq_right hs,zero_mul,mul_zero,le_refl]

end
end JSP960.TrueFourCycle

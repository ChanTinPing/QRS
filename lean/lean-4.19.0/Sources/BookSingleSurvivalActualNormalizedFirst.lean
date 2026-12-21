module

public import BookSingleSurvivalSpreadFromGuard
public import BookSingleSurvivalThinCutNumerics
public import BookSingleSurvivalCavityNormalization
@[expose] public section

/-! # One finite formula for the actual normalized aggregate lower moment -/
namespace JSP960.BookSingleSurvival.ActualNormalizedFirst
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.BookJointSurvival
open JSP960.CodegreeMomentAssembly JSP960.CodegreeDistinctOverlap JSP960.BookPrivateCavity
open PrefixCompletion PrefixMixture GatedMoment FirstMoment FirstNormalization ThinCutNumerics CavityNormalization
open AllPairPool SpreadFromGuard MarkedReplay MarkedCover
open scoped BigOperators
set_option maxHeartbeats 1400000
noncomputable section

def lowWitnessBudget (cap steps k : ℕ) (m₀ Ymin deltaTrack deltaPool D : ℝ) : ℝ :=
  8*Real.exp ((k:ℝ)*deltaPool)*baseBudget D*(uniformSpreadMultiplier cap steps Ymin deltaTrack m₀)*
    ((m₀-3*(steps:ℝ))/m₀)*(k:ℝ)^2

def actualLowerError (k : ℕ) (D deltaPool eps commonBad witness : ℝ) : ℝ :=
  (k:ℝ)*(deltaPool+((k:ℝ)-1)/D)+commonBad+
    (k:ℝ)*(2*eps+(1+2*D)⁻¹)+witness

/-- The true common tracked guard and physical-host local cavity
certificate imply a normalized aggregate first moment without a
further template probability hypothesis. The cutoff and terminal
densities are separate. -/
theorem actual_normalized_first_from_guard
    (T : Finset Offer) (U : Finset ℕ) (g : Graph)
    (good : ℕ → Graph → Prop) (k d n B K steps : ℕ)
    (hk : 2 ≤ k) (hU : U.card = n) (hn : 0 < n)
    (hRoster : ∀ t, t ∈ T ↔ faceVerts t ⊆ U)
    (m₀ Ymin deltaTrack deltaPool D eps commonBad nominal : ℝ)
    (hD : 0 < D) (hYmin : 0 < Ymin) (hm : 0 < m₀-3*(steps:ℝ))
    (hTrack : 0 ≤ deltaTrack) (hPool0 : 0 ≤ deltaPool) (he0 : 0 ≤ eps)
    (hBad0 : 0 ≤ commonBad) (hnom : 0 ≤ nominal) (hnom₂ : nominal^2 = 1/(2*(n:ℝ)))
    (hDcal : D = (n:ℝ)*((m₀-3*(steps:ℝ))/m₀)^2)
    (hB : (B:ℝ) ≤ (K:ℝ)*D)
    (hTail : longBudget D K d ≤ (m₀-3*(steps:ℝ))/m₀)
    (hTrackBudget : spreadLoss (6*d+5) Ymin deltaTrack ≤ 1)
    (hGate : 1-commonBad ≤ guardedSeedSurvival T ∅ good steps 0 g)
    (hGood : ∀ i G, good i G → G.Nodup ∧ (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
      ∃ Y : ℝ, Ymin ≤ Y ∧
        ∀ e ∈ G,
          (1-deltaTrack)*Y ≤ ((trackingWedges T G e).card:ℝ) ∧
          ((trackingWedges T G e).card:ℝ) ≤ (1+deltaTrack)*Y)
    (hPool : ∀ G, good steps G → ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      (1-deltaPool)*D ≤ ((allPairWedges T G (edge u v)).card:ℝ) ∧
      ((allPairWedges T G (edge u v)).card:ℝ) ≤ (1+deltaPool)*D)
    (hLocal : ∀ A ∈ U.powersetCard 2, ∀ u v : ℕ, u ≠ v → A = {u,v} →
      ∀ G, good steps G →
      let tip : {x // x ∈ U \ A} → ℕ := Subtype.val
      ∀ C ∈ (availableTips u v tip G).powersetCard k, ∀ hBook : ∀ r : Tags {j // j ∈ C},
        watchedEdge u v (fun j : {j // j ∈ C} => tip j.1) r ∈ G.toFinset,
          Nonempty (LocalBookInput T G u v (fun j : {j // j ∈ C} => tip j.1) hBook d n B D
            (((1-eps)*benchmark D 1)^(2*k))))
    (hError : actualLowerError k D deltaPool eps commonBad
      (lowWitnessBudget (6*d+5) steps k m₀ Ymin deltaTrack deltaPool D) ≤ 1) :
    (1-actualLowerError k D deltaPool eps commonBad
      (lowWitnessBudget (6*d+5) steps k m₀ Ymin deltaTrack deltaPool D))*mass n k nominal ≤
      first (mixedLaw T steps g) (allSecondBooks U k) (mixedGatedHit T steps 0 g good) := by
  classical
  let N := ⌈(1-deltaPool)*D⌉₊
  let Cap := (1+deltaPool)*D
  let R := Real.exp ((k:ℝ)*deltaPool)
  let S := uniformSpreadMultiplier (6*d+5) steps Ymin deltaTrack m₀
  let p := (m₀-3*(steps:ℝ))/m₀
  let r := 8*R*baseBudget D*S*p*(k:ℝ)^2
  let a := ((1-eps)*benchmark D 1)^(2*k)
  let q := (k:ℝ)*(2*eps+(1+2*D)⁻¹)
  have hM0 : 0 < m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) steps]
  have hp : 0 ≤ p := by unfold p; positivity
  have hCap : 0 ≤ Cap := by unfold Cap; positivity
  have hR : 0 ≤ R := Real.exp_nonneg _
  have hS : 0 ≤ S := Real.exp_nonneg _
  have hBase : 0 ≤ baseBudget D := by
    have h := OffPathEnvelope.scale_pos hD.le
    unfold baseBudget
    positivity
  have hW0 : 0 ≤ r := by unfold r; positivity
  have hK : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have heN : 0 ≤ deltaPool+((k:ℝ)-1)/D := by
    exact add_nonneg hPool0 (div_nonneg (by linarith) hD.le)
  have haQ0 : 0 ≤ 2*eps+(1+2*D)⁻¹ := by positivity
  have hQ := mul_le_mul_of_nonneg_right hK haQ0
  have hQ' : 2*eps+(1+2*D)⁻¹ ≤ q := by simpa only [one_mul] using hQ
  have hq0 : 0 ≤ q := by unfold q; positivity
  change (k:ℝ)*(deltaPool+((k:ℝ)-1)/D) + commonBad + q + r ≤ 1 at hError
  have hq1 : q ≤ 1 := by nlinarith only [hError, mul_nonneg (Nat.cast_nonneg k) heN,hBad0,hW0]
  have hComb : 2*eps+(1+2*D)⁻¹ ≤ 1 := hQ'.trans hq1
  have hε : eps ≤ 1 := by
    have hi : 0 ≤ (1+2*D)⁻¹ := by positivity
    linarith
  have ha : 0 ≤ a := by
    have h := benchmark_pos hD.le (by norm_num : (0:ℝ) ≤ 1)
    exact pow_nonneg (mul_nonneg (by linarith) h.le) _
  have hSpread := uniform_spread_from_tracking T good g (6*d+5) steps m₀ Ymin deltaTrack hm hYmin hTrack
    hTrackBudget hGood
  have hPop (A : Finset ℕ) (hA : A ∈ U.powersetCard 2) (u v : ℕ) (huv : u ≠ v)
      (he : A = {u,v}) (G : Graph) (hG : good steps G) :
      let tip : {x // x ∈ U \ A} → ℕ := Subtype.val
      let V := availableTips u v tip G
      (V.card:ℝ) ≤ Cap ∧ N ≤ V.card ∧
      ∀ C ∈ V.powersetCard k, ∀ hBook : ∀ r : Tags {j // j ∈ C},
        watchedEdge u v (fun j : {j // j ∈ C} => tip j.1) r ∈ G.toFinset,
          Nonempty (LocalBookInput T G u v (fun j : {j // j ∈ C} => tip j.1) hBook d n B D a) := by
    have hAU := (Finset.mem_powersetCard.mp hA).1
    have hu : u ∈ U := hAU (by simp [he])
    have hv : v ∈ U := hAU (by simp [he])
    have hRight : (commonNeighbors U A (fun x y => edge x y ∈ G)).card =
        (allPairWedges T G (edge u v)).card := by
      rw [he,allPairWedges_card_eq_commonNeighbors T U hRoster hu hv huv G]
    have hh := (cutoff_pool_card_eq_common_neighbors U A u v he G).trans hRight
    have hh' := hPool G hG u hu v hv huv
    change ((availableTips u v (fun x : {x // x ∈ U \ A} => x.1) G).card:ℝ) ≤ Cap ∧ _ ∧ _
    rw [hh]
    refine ⟨hh'.2,(Nat.ceil_le).2 hh'.1,hLocal A hA u v huv he G hG⟩
  have hFirst := mixed_aggregate_first T good steps 0 g U k d n B K N hk hU.le
    Cap D p S R a hCap hD hp hS hR ha hDcal hB hTail
    (fun j _ => completion_power_corridor D deltaPool hD.le hPool0 j k)
    hSpread (fun A hA u v huv he G hG => hPop A hA u v huv he G (by simpa using hG))
  rw [hU] at hFirst
  have hN := rounded_pool_toll D deltaPool hD N k (Nat.le_ceil _)
  have ha' := terminal_rate_calibration D eps nominal k n hD.le he0 hnom hnom₂ hn hq1 hComb
  have h := aggregate_mass_calibration n N k D a nominal
    (first (mixedLaw T steps g) (allSecondBooks U k) (mixedGatedHit T steps 0 g good))
    (guardedSeedSurvival T ∅ good steps 0 g) r (deltaPool+((k:ℝ)-1)/D) commonBad q r
    hD.le ha hnom heN hBad0 hq0 hW0 hError (by omega) hN hGate le_rfl ha' (by simpa only [r,mul_assoc] using hFirst)
  exact h

end
end JSP960.BookSingleSurvival.ActualNormalizedFirst


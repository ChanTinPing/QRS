module

public import TrueFourCycleIndependentOffShortSoleAliasRimShortExclusions
public import RemovalTerminalLawEarlyTrackingBFLMomentPhysical
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Read each ordered rim independently of the trunk: the physical
face is recovered from its three labels, and the exiting pivot from
the anchor and next rim position. -/
theorem off_short_alias_rim_trace_unique (x s : ℕ) (L : List ℕ) (W V : DegreeGateWord)
    (hW : OffShortAliasRimTrace x s L W) (hV : OffShortAliasRimTrace x s L V) : W=V := by
  induction L generalizing s W V with
  | nil => cases W <;> cases V <;> simp_all [OffShortAliasRimTrace]
  | cons y L ih =>
    cases W with
    | nil => simp [OffShortAliasRimTrace] at hW
    | cons u W =>
      cases V with
      | nil => simp [OffShortAliasRimTrace] at hV
      | cons v V =>
        rcases u with ⟨τ,e⟩
        rcases v with ⟨σ,f⟩
        have he : (τ,e)=(σ,f) :=
          Prod.ext (offer_eq_of_verts_eq (hW.1.trans hV.1.symm)) (hW.2.1.trans hV.2.1.symm)
        rw [he,ih y W V hW.2.2.2 hV.2.2.2]

/-- Actual stopped first moment for the labeled wheel bank (and the
common-exit bank with its initial two-edge extension). The only
template data are the exact vertex/edge exponents; the strict
fixed-seed spread pays each labeling on the common true guard. -/
theorem off_short_alias_true_stopped_wheel_bank
    {I : Type*} (A : Finset I) (seed : I→Finset Edge)
    (N i u : ℕ) (good : ℕ→Graph→Prop) (δ K : ℝ)
    (hδ : 0≤δ) (hK : 0<K)
    (hm : 0<lowerCommonM₀ N-3*(i:ℝ))
    (hG : ∀ j G,good j G→G.Nodup ∧
       (G.toFinset.card:ℝ)=lowerCommonM₀ N-3*(j:ℝ) ∧ G.toFinset.Nonempty ∧
       (∀ e∈G,e.1<e.2) ∧ (∀ e∈G,
         (1-δ)*(K*(lowerCommonM₀ N-3*(j:ℝ))^2)≤
           ((trackingWedges (physicalCompleteOffers N) G e).card:ℝ) ∧
         ((trackingWedges (physicalCompleteOffers N) G e).card:ℝ)≤
           (1+δ)*(K*(lowerCommonM₀ N-3*(j:ℝ))^2)))
    (hCard : A.card≤N^(u+1))
    (hSeed : ∀ a∈A,(seed a).card=2*u ∧ bflMomentSeedValid (range N) (seed a)) :
    let m₀ := lowerCommonM₀ N
    let m := m₀-3*(i:ℝ)
    let p := m/m₀
    let h := (N:ℝ)*p^2
    let e := 2*δ*(Real.log m₀-Real.log m)+(2*u:ℕ)/(K*m^2)+3/m
    guardedHostMean (physicalCompleteOffers N) good
      (fun G=>∑ a∈A,hostSeedIndicator (seed a) G) i 0 (physicalCompleteGraph N) ≤
      Real.exp ((2*u:ℕ)*e)*((N:ℝ)*h^u) := by
  intro m₀ m p h e
  have hm₀ : 0 < m₀ := by unfold m₀; linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hp : 0≤p := div_nonneg hm.le hm₀.le
  rw [guardedHostMean_finite_sum]
  calc
    _ ≤ ∑ _a∈A,Real.exp ((2*u:ℕ)*e)*p^(2*u) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [guardedHostMean_seed]
      have hs := guarded_union_spread_uniform_size (physicalCompleteOffers N) (range N)
        good (physicalCompleteGraph N) m₀ δ K i (2*u) hm hδ hK hG
        (seed a) (hSeed a ha).1.le (hSeed a ha).2
      simpa only [(hSeed a ha).1] using hs
    _ = Real.exp ((2*u:ℕ)*e)*((A.card:ℝ)*p^(2*u)) := by simp; ring
    _ ≤ Real.exp ((2*u:ℕ)*e)*((N:ℝ)^(u+1)*p^(2*u)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (pow_nonneg hp _)) (Real.exp_nonneg _)
    _ = _ := by rw [(off_fresh_short_wheel_scale (N:ℝ) p h u rfl).1]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

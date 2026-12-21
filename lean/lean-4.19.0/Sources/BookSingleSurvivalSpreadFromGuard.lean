module

public import BookSingleSurvivalFirstNormalization
public import BookSingleSurvivalAllPairPool
@[expose] public section

/-! # One global tracked prefix certifies the required positive-query spread -/
namespace JSP960.BookSingleSurvival.SpreadFromGuard
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators
noncomputable section

def spreadLoss (cap : ℕ) (Ymin delta : ℝ) : ℝ :=
  2*delta+(cap:ℝ)/(2*Ymin)

def uniformSpreadMultiplier (cap steps : ℕ) (Ymin delta m₀ : ℝ) : ℝ :=
  let m := m₀-3*(steps:ℝ)
  Real.exp ((cap:ℝ)*(spreadLoss cap Ymin delta*(Real.log m₀-Real.log m)+3/m))

/-- The common prefix codegree corridor implies a simultaneous
positive-query survival bound for every fixed support up to the same
cardinality cap, even if that support contains a triangle. This is a
deterministic consequence of the guard, not a claim the guard holds
with high probability. -/
theorem uniform_spread_from_tracking
    (T : Finset Offer) (good : ℕ → Graph → Prop) (g : Graph)
    (cap steps : ℕ) (m₀ Ymin delta : ℝ)
    (hm : 0 < m₀-3*(steps:ℝ)) (hYmin : 0 < Ymin) (hδ : 0 ≤ delta)
    (hε : spreadLoss cap Ymin delta ≤ 1)
    (hGood : ∀ i G, good i G → G.Nodup ∧ (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
      ∃ Y : ℝ, Ymin ≤ Y ∧
        ∀ e ∈ G,
          (1-delta)*Y ≤ ((trackingWedges T G e).card:ℝ) ∧
          ((trackingWedges T G e).card:ℝ) ≤ (1+delta)*Y) :
    let p := (m₀-3*(steps:ℝ))/m₀
    ∀ F : Finset Edge, F.card ≤ cap →
      guardedSeedSurvival T F good steps 0 g ≤ uniformSpreadMultiplier cap steps Ymin delta m₀ * p^F.card := by
  intro p F hF
  let e := spreadLoss cap Ymin delta
  have he : 0 ≤ e := by unfold e spreadLoss; positivity
  have hCap : (F.card:ℝ) ≤ cap := by exact_mod_cast hF
  have hPos : 0 < m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) steps]
  have hh := guarded_seed_spread_upper T F good g m₀ e steps hm he hε
  have hRel : ∀ i G, good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
      ∃ Y δ : ℝ, 0 < Y ∧ 0 ≤ δ ∧
        (∀ e ∈ G, (1-δ)*Y ≤ ((trackingWedges T G e).card:ℝ) ∧
          ((trackingWedges T G e).card:ℝ) ≤ (1+δ)*Y) ∧
        2*δ*(F.card:ℝ)*Y+(F.card.choose 2:ℝ) ≤ e*(F.card:ℝ)*Y := by
    intro i G hG
    obtain ⟨hg,hm',hm'',Y,hY,hc⟩ := hGood i G hG
    refine ⟨hg,hm',hm'',Y,delta,hYmin.trans_le hY,hδ,hc,?_⟩
    have hq : (F.card.choose 2:ℝ) ≤ (cap:ℝ)*(F.card:ℝ)/2 := by
      rw [Nat.cast_choose_two]
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) F.card)
        (show 0 ≤ (cap:ℝ)-(F.card:ℝ)+1 by linarith)]
    have hqh : (cap:ℝ)*(F.card:ℝ)/2 ≤ (cap:ℝ)/(2*Ymin)*(F.card:ℝ)*Y := by
      calc
        _ = ((cap:ℝ)/(2*Ymin)*(F.card:ℝ))*Ymin := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hY (by positivity)
    apply (add_le_add_right (hq.trans hqh) (2*delta*(F.card:ℝ)*Y)).trans_eq
    unfold e spreadLoss
    ring
  have hs := hh hRel
  refine hs.trans ?_
  let m := m₀-3*(steps:ℝ)
  have hl : 0 ≤ Real.log m₀-Real.log m :=
    sub_nonneg.mpr (Real.log_le_log hm (by dsimp [m]; linarith [Nat.cast_nonneg (α:=ℝ) steps]))
  have hx : 0 ≤ e*(Real.log m₀-Real.log m)+3/m := by positivity
  have hp : 0 ≤ p := by unfold p; positivity
  change p^F.card * Real.exp ((F.card:ℝ)*(e*(Real.log m₀-Real.log m)+3/m)) ≤ _
  rw [mul_comm (p^F.card)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCap hx)

end
end JSP960.BookSingleSurvival.SpreadFromGuard


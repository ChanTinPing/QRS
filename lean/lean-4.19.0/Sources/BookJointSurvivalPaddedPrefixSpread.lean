module

public import BookJointSurvivalAsymptoticUpper
public import RemovalTerminalLawEarlyTrackingInducedSpread
@[expose] public section

/-! Large witness supports need an induced-neighborhood guard, not
the quadratic worst-case overlap budget. Keep the resulting error
*per specified edge*; a polynomial-size support must not be asked to
have the same near-one multiplicative loss as a logarithmic seed. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.GlobalRankLaw
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq _
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

noncomputable def inducedSpreadLoss (cap : ℕ) (n p δ ell : ℝ) : ℝ :=
  2*δ+8*(cap:ℝ)/(n*p)+2*ell/(n*p^2)

noncomputable def paddedSpreadExponent (cap steps : ℕ) (n m₀ δ ell : ℝ) : ℝ :=
  let m := m₀-3*(steps:ℝ)
  let p := m/m₀
  inducedSpreadLoss cap n p δ ell*(Real.log m₀-Real.log m)+3/m

noncomputable def paddedPrefixDensity (cap steps : ℕ) (n m₀ δ ell : ℝ) : ℝ :=
  (m₀-3*(steps:ℝ))/m₀ * Real.exp (paddedSpreadExponent cap steps n m₀ δ ell)

structure InducedSpreadTracker (T : Finset Offer) (good : ℕ → Graph → Prop)
    (cap steps : ℕ) (n m₀ δ ell : ℝ) : Prop where
  point : ∀ i G, good i G →
    i ≤ steps ∧ G.Nodup ∧ (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
    (∀ e ∈ G, e.1 < e.2) ∧
    (∀ e ∈ G,
      (1-δ)*(n*((m₀-3*(i:ℝ))/m₀)^2) ≤ ((trackingWedges T G e).card:ℝ) ∧
      ((trackingWedges T G e).card:ℝ) ≤ (1+δ)*(n*((m₀-3*(i:ℝ))/m₀)^2)) ∧
    (∀ U : Finset ℕ, 2 ≤ U.card → U.card ≤ 2*cap →
      (inducedTrackCount (inducedGuardEdges U) G:ℝ) ≤
        2*((m₀-3*(i:ℝ))/m₀)*(U.card:ℝ)^2+ell*U.card)

theorem inducedLoss_nonneg (cap : ℕ) {n p δ ell : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hδ : 0 ≤ δ) (he : 0 ≤ ell) :
    0 ≤ inducedSpreadLoss cap n p δ ell := by unfold inducedSpreadLoss; positivity

theorem paddedSpreadExponent_nonneg (cap steps : ℕ) {n m₀ δ ell : ℝ}
    (hn : 0 < n) (hm : 0 < m₀-3*(steps:ℝ)) (hδ : 0 ≤ δ) (he : 0 ≤ ell) :
    0 ≤ paddedSpreadExponent cap steps n m₀ δ ell := by
  unfold paddedSpreadExponent
  have hm₀ : 0 < m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) steps]
  have hp := div_pos hm hm₀
  have h1 := inducedLoss_nonneg cap hn hp hδ he
  have h2 : 0 ≤ Real.log m₀-Real.log (m₀-3*(steps:ℝ)) :=
    sub_nonneg.mpr (Real.log_le_log hm (by linarith [Nat.cast_nonneg (α:=ℝ) steps]))
  exact add_nonneg (mul_nonneg h1 h2) (div_nonneg (by norm_num) hm.le)

set_option maxHeartbeats 1000000 in
theorem prefix_induced_spread_padded (T : Finset Offer) (g : Graph) (good : ℕ → Graph → Prop)
    (cap steps : ℕ) {n m₀ δ ell : ℝ}
    (hn : 0 < n) (hm : 0 < m₀-3*(steps:ℝ)) (hδ : 0 ≤ δ) (he : 0 ≤ ell)
    (hGuard : InducedSpreadTracker T good cap steps n m₀ δ ell)
    (hcanon : ∀ e ∈ g.toFinset,e.1 < e.2)
    (hSmall : inducedSpreadLoss cap n ((m₀-3*(steps:ℝ))/m₀) δ ell ≤ 1) :
    ∀ F : Finset Edge, F.card ≤ cap →
      prob (prefixLaw T steps g) (bareSeed (host g) (fun w => decide (traceGood good 0 g w)) F) ≤
        (paddedPrefixDensity cap steps n m₀ δ ell)^F.card := by
  intro F hF
  let m := m₀-3*(steps:ℝ)
  let p := m/m₀
  have hm₀ : 0 < m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) steps]
  have hp : 0 < p := div_pos hm hm₀
  have hp' : 0 ≤ paddedPrefixDensity cap steps n m₀ δ ell := by
    change 0 ≤ p * Real.exp _
    positivity
  by_cases hIn : F ⊆ g.toFinset
  · let V := extraSupport F
    have hV : V.card ≤ 2*cap := (extraSupport_card_le F).trans (Nat.mul_le_mul_left _ hF)
    have hType : ∀ e ∈ F, e.1 < e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V := by
      intro e he
      exact ⟨hcanon e (hIn he),Finset.mem_biUnion.mpr ⟨e,he,by simp⟩,
        Finset.mem_biUnion.mpr ⟨e,he,by simp⟩⟩
    have hDeg : ∀ v ∈ V, ((seedNeighborSet F V v).card:ℝ) ≤ 2*(cap:ℝ) := by
      intro v _
      have hSub : seedNeighborSet F V v ⊆ V := by
        unfold seedNeighborSet
        exact Finset.filter_subset _ _
      have hz := (Finset.card_le_card hSub).trans hV
      exact_mod_cast hz
    let E := inducedSpreadLoss cap n p δ ell
    have hE := inducedLoss_nonneg cap hn hp hδ he
    have hSpread := guarded_seed_spread_upper_induced T F V hType good g m₀ E (2*(cap:ℝ)) ell
      steps hm hE hSmall he hDeg ?_
    · rw [prefix_bareSeed_eq_stopped_spread]
      refine hSpread.trans_eq ?_
      change p^F.card*Real.exp ((F.card:ℝ)*(E*(Real.log m₀-Real.log m)+3/m)) =
        (p*Real.exp (E*(Real.log m₀-Real.log m)+3/m))^F.card
      rw [mul_pow,Real.exp_natCast_mul]
    · intro i G hg
      obtain ⟨hi,hG,hCard,hNE,heG,hCode,hInd⟩ := hGuard.point i G hg
      let q := (m₀-3*(i:ℝ))/m₀
      let Y := n*q^2
      have hpq : p ≤ q := by
        apply div_le_div_of_nonneg_right _ hm₀.le
        have hi' : (i:ℝ) ≤ steps := by exact_mod_cast hi
        change m₀-3*(steps:ℝ) ≤ m₀-3*(i:ℝ)
        linarith
      have hq : 0 < q := hp.trans_le hpq
      have hY : 0 < Y := by unfold Y; positivity
      refine ⟨hG,hCard,hNE,heG,Y,δ,q,hY,hδ,hq.le,hCode,
        fun U hU hU₁ => hInd U hU₁ ((Finset.card_le_card hU).trans hV),?_⟩
      have hQ : 8*(cap:ℝ)/(n*p) * (n*q^2) ≥ 8*(cap:ℝ)*q := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (show 0 < n*p by positivity)).mpr
        have h := mul_le_mul_of_nonneg_right hpq (show 0 ≤ 8*(cap:ℝ)*n*q by positivity)
        convert h using 1 <;> ring
      have hEll : 2*ell/(n*p^2)*(n*q^2) ≥ 2*ell := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (show 0 < n*p^2 by positivity)).mpr
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hpq 2) hn.le) (by positivity)
      have hh := add_le_add hQ hEll
      have hhn := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) F.card)
      unfold E inducedSpreadLoss Y
      nlinarith only [hhn]
  · have hNone (w : PrefixTrace steps) : bareSeed (host g) (fun w => decide (traceGood good 0 g w)) F w = false := by
      cases hh : bareSeed (host g) (fun w => decide (traceGood good 0 g w)) F w
      · rfl
      · have hS : F ⊆ (host g w).toFinset := by
          simp only [bareSeed,Bool.and_eq_true,decide_eq_true_eq] at hh
          exact hh.2
        exact (hIn (fun e he => List.mem_toFinset.mpr (host_subset g w e (List.mem_toFinset.mp (hS he))))).elim
    simp only [prob,hNone,bit,Bool.false_eq_true,ite_false,mul_zero,Finset.sum_const_zero]
    exact pow_nonneg hp' _

end JSP960.BookJointSurvival.Timeline


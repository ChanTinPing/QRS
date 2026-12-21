module

public import BookPrivateCavityIntegerSemigroup
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Filter NormedSpace Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookSingleSurvival.IntegerCut
open scoped Topology BigOperators
noncomputable section
noncomputable local instance : DecidableEq Offer := Classical.decEq _
noncomputable local instance : DecidableEq Offer := Classical.decEq _

/-! Keep the local anchor discrepancy before summing stars: for a
distinguished effective path it is this uniform local power, not the
norm of the full pair-of-resource operator, that gives flat entries. -/
set_option maxHeartbeats 1600000 in
theorem eventually_wheels_to_local_link_power
    (j : ℕ) {a s : ℝ} (ha : 0 < a) (has : a ≤ s)
    (hj : 3 ≤ 2^(j+1)) (hsize : 1 ≤ s*((2^j-1:ℕ):ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (g : Graph) (os : List Offer) (_hw : ∀ a ∈ os.toFinset, Eligible g a),
      ∀ (D δ η : ℝ),
      (N:ℝ)^s ≤ D → D ≤ (N:ℝ) → 0 ≤ δ → δ ≤ (N:ℝ)^(-a) → η ≤ (N:ℝ)^(-a) →
      (∀ a, Eligible g a → a ∈ os.toFinset) →
      (∀ e ∈ g.toFinset, e.1 < e.2) → (∀ e ∈ g.toFinset, e.2 < N) →
      (∀ e ∈ g.toFinset, |((edgeHitChoices os.toFinset e).card:ℝ)-D| ≤ δ*D) →
      (∀ u : GraphVertex g, ∀ b : ℕ, b+3 < 2^(j+1) →
        ((motifLive (Finset.univ : Finset (WheelEmbedding N b u.1)) wheelRequired g).card:ℝ) ≤
          2*D^(b+3)) →
      (∀ u : GraphVertex g,
        ((motifLive (Finset.univ : Finset (WheelEmbedding N (2^(j+1)-3) u.1))
          wheelRequired g).card:ℝ) ≤ (1+η)*D^(2^(j+1))) →
      ∀ u : GraphVertex g,
        ‖localLinkDiscrepancy (physicalTransition g os.toFinset _hw D)
         (graphLeft g) (graphRight g) u‖ ≤ δ+(N:ℝ)^(-(a/(2*((2^(j+1):ℕ):ℝ)))) := by
  classical
  let γ := a/(2*((2^(j+1):ℕ):ℝ))
  have hNcast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htrace := hNcast.eventually (eventually_wheel_trace_budget j (show (0:ℝ) ≤ 2 by norm_num) ha has hsize)
  have hD4 := hNcast.eventually ((tendsto_rpow_atTop ha).eventually_ge_atTop 4)
  have hδHalf := hNcast.eventually ((tendsto_rpow_atTop ha).eventually_ge_atTop 2)
  filter_upwards [htrace,hD4,hδHalf,eventually_ge_atTop (3:ℕ)] with
    N htraceN hD4N hδHalfN hN g os hw D δ η hD hDm hδ0 hδ hη
    hpool hsort hbounds hguard hwheel hmain
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have hNp : (0:ℝ) < N := by linarith
  have hDa := (Real.rpow_le_rpow_of_exponent_le hN1 has).trans hD
  have hDmin : 4 ≤ D := hD4N.trans hDa
  have hDpos : 0 < D := by linarith
  have hδhalf : δ ≤ 1/2 := by
    refine hδ.trans ?_
    rw [Real.rpow_neg hNp.le,← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hδHalfN
  obtain ⟨_,hf,_⟩ := physical_counts_from_live_guard g os.toFinset hw hDpos hδhalf hDmin hguard
  let Δ := ⌊2*D⌋₊
  have hΔ1 : 1 ≤ Δ := (Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith)
  have hΔ2 : (Δ:ℝ) ≤ 2*D := Nat.floor_le (by positivity)
  have hHi (e : Edge) (he : e ∈ g.toFinset) : (edgeHitChoices os.toFinset e).card ≤ Δ := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    have hh := (abs_le.mp (hguard e he)).2
    have h := mul_le_mul_of_nonneg_right hδhalf hDpos.le
    linarith
  let β := (N:ℝ)^(-γ)
  have hβ : 0 ≤ β := Real.rpow_nonneg hNp.le _
  have hNo (e : CutEdge g) := (hsort e.1 e.2).ne
  have hLoc (u : GraphVertex g) :
      ‖localLinkDiscrepancy (physicalTransition g os.toFinset hw D)
        (graphLeft g) (graphRight g) u‖ ≤ δ+β := by
    apply physical_link_discrepancy_of_trace g os.toFinset hw hDpos hδ0 hβ hNo hf u j
    rw [physicalLink_trace_walk]
    have hβ' : β = (N:ℝ)^(-a/(2*((2^(j+1):ℕ):ℝ))) := by unfold β γ; rw [neg_div]
    have hBudget := htraceN D η δ hD hη hδ0 hδ
    rw [← hβ'] at hBudget
    exact physical_dyadic_walk_bound_of_wheels N j hj g os.toFinset hw hpool hsort hbounds u
      (by linarith) hΔ1 hΔ2 hHi (by norm_num) (hwheel u)
      ((div_le_iff₀ (pow_pos hDpos _)).mpr (hmain u)) hBudget
  exact hLoc

#print axioms eventually_wheels_to_local_link_power
end
end JSP960.BookPrivateCavity

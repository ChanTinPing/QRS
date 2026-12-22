module

public import BookPrivateCavityIntegerCut
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Asymptotics MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.Eager
open JSP960.BookSingleSurvival.IntegerCut
noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem eventually_wheels_to_semigroup
    (j k : ℕ) {a s v : ℝ} (ha : 0 < a) (hv : 0 < v) (has : a ≤ s)
    (hj : 3 ≤ 2^(j+1)) (hsize : 1 ≤ s*((2^j-1:ℕ):ℝ))
    (hk : 8 ≤ (a/(2*((2^(j+1):ℕ):ℝ)))*(k:ℝ)) :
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
      ∀ (_w : CutEdge g), ∀ t ∈ Icc 0 (normalizedFinalTime D),
        ‖NormedSpace.exp ((-t) • physicalTransition g os.toFinset _hw D)‖ ≤ (N:ℝ)^v := by
  classical
  let γ := a/(2*((2^(j+1):ℕ):ℝ))
  have hγ : 0 < γ := by unfold γ; positivity
  have hγa : γ ≤ a := by
    have hh : (1:ℝ) ≤ ((2^(j+1):ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2^(j+1) by omega)
    unfold γ
    apply (div_le_iff₀ (show 0 < 2*((2^(j+1):ℕ):ℝ) by positivity)).mpr
    nlinarith [mul_nonneg ha.le (show 0 ≤ 2*((2^(j+1):ℕ):ℝ)-1 by linarith)]
  have hNcast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsp := hNcast.eventually (eventually_semigroup_budget k (show 0<γ/2 by linarith) hv
    (by linarith only [hk]))
  have hγevent := hNcast.eventually ((tendsto_rpow_atTop (show 0<γ/2 by linarith)).eventually_ge_atTop 4)
  have htrace := hNcast.eventually (eventually_wheel_trace_budget j (show (0:ℝ) ≤ 2 by norm_num) ha has hsize)
  have hD4 := hNcast.eventually ((tendsto_rpow_atTop ha).eventually_ge_atTop 4)
  have hδHalf := hNcast.eventually ((tendsto_rpow_atTop ha).eventually_ge_atTop 2)
  filter_upwards [hsp,htrace,hγevent,hD4,hδHalf,eventually_ge_atTop (3:ℕ)] with
    N hspN htraceN hγN hD4N hδHalfN hN g os hw D δ η hD hDm hδ0 hδ hη
    hpool hsort hbounds hguard hwheel hmain w t ht
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have hNp : (0:ℝ) < N := by linarith
  have hDa := (Real.rpow_le_rpow_of_exponent_le hN1 has).trans hD
  have hDmin : 4 ≤ D := hD4N.trans hDa
  have hDpos : 0 < D := by linarith
  have hδhalf : δ ≤ 1/2 := by
    refine hδ.trans ?_
    rw [Real.rpow_neg hNp.le,← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hδHalfN
  obtain ⟨hc,hf,_⟩ := physical_counts_from_live_guard g os.toFinset hw hDpos hδhalf hDmin hguard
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
  have hGlobal := physical_local_link_to_resource g os.toFinset hw D hNo (add_nonneg hδ0 hβ) hLoc
  let : Nonempty (GraphVertex g) := ⟨graphLeft g w⟩
  let A := (physicalCatalog g os.toFinset hw).toPrivateIncidence (cutCatalog_incidence _ _ _)
  let S := normalizedFinalTime D
  have hS0 : 0 ≤ S := (normalizedFinalTime_pos hDpos).le
  have hS := normalizedFinalTime_le_log (show (3:ℝ) ≤ N by exact_mod_cast hN) hDpos hDm
  have hηsmall : 2*(δ+β) ≤ (N:ℝ)^(-(γ/2)) := by
    have hδ' := hδ.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : -a ≤ -γ))
    have hh := mul_le_mul_of_nonneg_right hγN (Real.rpow_nonneg hNp.le (-γ))
    rw [← Real.rpow_add hNp,show γ/2 + -γ = -(γ/2) by ring] at hh
    change δ ≤ β at hδ'
    change 4*β ≤ _ at hh
    linarith only [hδ',hh]
  have hb : spectralBudget (CutEdge g) S 2 (2*(δ+β)) k ≤ (N:ℝ)^v :=
    hspN _ _ _ (Real.sqrt_nonneg _) (physical_resource_sqrt_le hsort hbounds) hS0 hS
      (by positivity) hηsmall
  refine (transition_spectral_semigroup A (graphLeft g) (graphRight g) (graphDegree_pos g)
    hS0 hDpos (by norm_num) (by positivity) ?_ hGlobal k t ht).trans hb
  intro i
  have hcard : (A.faces i).card = ((physicalCatalog g os.toFinset hw).offers i).card :=
    toPrivateIncidence_card _ _ i
  rw [hcard]
  exact hc i

theorem eventually_integerCut_semigroup
    {a ε v : ℝ} (ha : 0<a) (hv : 0<v) (hε : 0<ε) (hε1 : ε≤1/2)
    (haε : a/4≤2*ε) (j k : ℕ) (hj : 3≤2^(j+1))
    (hSize : 1≤(2*ε)*((2^j-1:ℕ):ℝ))
    (hk : 8≤((a/4)/(2*((2^(j+1):ℕ):ℝ)))*(k:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (g : Graph) (os : List Offer) (_hw : ∀ t ∈ os.toFinset, Eligible g t),
      let x := (N:ℝ)
      let H := actualCut ε N
      let m₀ := (N.choose 2:ℝ)
      let D := wheelCutDensity N m₀ H
      (∀ t, Eligible g t → t ∈ os.toFinset) →
      (∀ e ∈ g.toFinset,e.1 < e.2) → (∀ e ∈ g.toFinset,e.2 < N) →
      (∀ e ∈ g.toFinset, |((edgeHitChoices os.toFinset e).card:ℝ)-D| ≤ x^(-a)*D) →
      wheelGuard N H (2^(j+1)-3) m₀ (x^(-a/4)) H g →
      ∀ (_w : CutEdge g), ∀ t ∈ Icc 0 (normalizedFinalTime D),
        ‖NormedSpace.exp ((-t) • physicalTransition g os.toFinset _hw D)‖ ≤ x^v := by
  have ha' : 0 < a/4 := by linarith
  have hbase := eventually_wheels_to_semigroup j k ha' hv haε hj hSize hk
  filter_upwards [hbase,eventually_ge_atTop (12:ℕ)] with N hbaseN hN
  intro g os hw
  dsimp only
  intro hpool hsort hbound hguard hWheel w t ht
  let x := (N:ℝ)
  let H := actualCut ε N
  let m₀ := (N.choose 2:ℝ)
  let D := wheelCutDensity N m₀ H
  let δ := x^(-a)
  let η := x^(-a/4)
  have hx : 2 ≤ x := by change (2:ℝ) ≤ (N:ℝ); exact_mod_cast (show 2≤N by omega)
  have hX1 : 1 ≤ x := by linarith
  have hB := wheel_integerCut_corridor hN hε.le hε1 H le_rfl
  have hDlo : x^(2*ε)≤D := hB.2.2.1
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg (by linarith) _
  have hδ : δ ≤ x^(-(a/4)) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hη : η ≤ x^(-(a/4)) := by unfold η; rw [neg_div]
  have hWheel' := hWheel.resolve_left (lt_irrefl H)
  have hl (u : GraphVertex g) (b : ℕ) (hb : b+3 < 2^(j+1)) :
      ((motifLive (Finset.univ : Finset (WheelEmbedding N b u.1))
        wheelRequired g).card:ℝ) ≤ 2*D^(b+3) := by
    have hb' : b ≤ (2^(j+1)-3) := by omega
    have h := hWheel' ⟨u.1,graphVertex_lt_of_bounded hsort hbound u⟩ b hb'
    have hη1 : η ≤ 1 := by
      unfold η
      rw [← Real.rpow_zero x]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    exact h.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by
      exact pow_nonneg ((Real.rpow_pos_of_pos (by linarith) _).le.trans hDlo) _))
  have hm (u : GraphVertex g) :
      ((motifLive (Finset.univ : Finset (WheelEmbedding N (2^(j+1)-3) u.1))
        wheelRequired g).card:ℝ) ≤ (1+η)*D^(2^(j+1)) := by
    have h := (hWheel' ⟨u.1,graphVertex_lt_of_bounded hsort hbound u⟩ (2^(j+1)-3) le_rfl).le
    rw [show 2^(j+1)-3+3=2^(j+1) by omega] at h
    exact h
  exact hbaseN g os hw D δ η hDlo hB.2.2.2 hδ0 hδ hη hpool hsort hbound hguard hl hm w t ht

end JSP960.BookPrivateCavity


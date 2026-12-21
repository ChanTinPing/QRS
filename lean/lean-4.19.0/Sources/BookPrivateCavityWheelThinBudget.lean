module

public import BookPrivateCavityWheelTail
public import RemovalTerminalLawEarlyTrackingBootstrap
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
noncomputable local instance : DecidableEq Offer := Classical.decEq _
open scoped BigOperators

theorem wheel_budget_relative {r Δ : ℕ} {τ c m D ξ Y U J : ℝ}
    (hτ : 0 ≤ τ) (hc : 0 < c) (hm : 3 < m) (hD : 0 < D)
    (hξ : 0 ≤ ξ) (hξh : ξ ≤ 1/2) (hY : 0 ≤ Y) (hU : 0 ≤ U) (hJ : 0 ≤ J)
    (hcapY : Y/(m-3)^(2*(r+3)) ≤ U*c)
    (hcapJ : wheelLossCap r Δ/(m-3)^(2*(r+3)) ≤ J*c/D) :
    let b : ℝ := (2*(r+3):ℕ)
    wheelScoreBudget r (τ/c) m D ξ Y Δ ≤ (3/m) *
      (τ*U*(3*b^2/m + 4*b*ξ + 2*b^2/D) + 3*b*U*J*τ^2/D) := by
  dsimp only
  let q := (m-3)^(2*(r+3))
  let b : ℝ := (2*(r+3):ℕ)
  have hq : 0 < q := pow_pos (sub_pos.mpr hm) _
  have hm0 : 0 < m := by linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hden : 0 < 1-ξ := by linarith
  have ha : (1+ξ)/(1-ξ) ≤ 3 := by apply (div_le_iff₀ hden).mpr; linarith
  have hhalf : (2*b*ξ+b^2/D)/(1-ξ) ≤ 4*b*ξ+2*b^2/D := by
    apply (div_le_iff₀ hden).mpr
    have hPos : 0 ≤ 2*b*ξ+b^2/D := by positivity
    have hh := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1-ξ by linarith) hPos
    rw [show 4*b*ξ+2*b^2/D = 2*(2*b*ξ+b^2/D) by ring]
    linarith
  have hhaz : motifRelativeHazardError m D ξ (2*(r+3)) ≤
      (3/m)*(3*b^2/m+4*b*ξ+2*b^2/D) := by
    change b^2*(3/m)^2+(3/m)*((2*b*ξ+b^2/D)/(1-ξ)) ≤ _
    have hh := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 3/m by positivity)
    calc
      _ ≤ b^2*(3/m)^2+(3/m)*(4*b*ξ+2*b^2/D) := add_le_add_right hh _
      _ = _ := by ring
  have hZ : 0 ≤ wheelLossCap r Δ := by unfold wheelLossCap; positivity
  have hF : 0 ≤ Y/q := div_nonneg hY hq.le
  have hG : 0 ≤ wheelLossCap r Δ/q := div_nonneg hZ hq.le
  have hθ : 0 ≤ τ/c := div_nonneg hτ hc.le
  have hL : 0 ≤ (3/m)*(3*b^2/m+4*b*ξ+2*b^2/D) := by positivity
  have hR : 0 ≤ 3*b*(3/m) := by positivity
  have hBias := mul_le_mul_of_nonneg_left (mul_le_mul hcapY hhaz (by
      unfold motifRelativeHazardError
      positivity) (by positivity)) hθ
  have hMean : (3/m)*(b*(1+ξ)/(1-ξ)) ≤ 3*b*(3/m) := by
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hb)
      (show 0 ≤ 3/m by positivity)
    calc
      _ = (3/m)*(b*((1+ξ)/(1-ξ))) := by ring
      _ ≤ (3/m)*(b*3) := hh
      _ = _ := by ring
  have hVariance := mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul hcapJ hcapY hF (by positivity)) hMean (by positivity) (by positivity))
    (sq_nonneg (τ/c))
  calc
    wheelScoreBudget r (τ/c) m D ξ Y Δ =
      (τ/c)*(Y/q*motifRelativeHazardError m D ξ (2*(r+3))) +
        (τ/c)^2*((wheelLossCap r Δ/q * (Y/q))*((3/m)*(b*(1+ξ)/(1-ξ)))) := by
          unfold wheelScoreBudget
          dsimp only [q,b]
          ring
    _ ≤ (τ/c)*(U*c*((3/m)*(3*b^2/m + 4*b*ξ + 2*b^2/D))) +
      (τ/c)^2*(J*c/D*(U*c)*(3*b*(3/m))) := add_le_add hBias hVariance
    _ = (3/m)*(τ*U*(3*b^2/m + 4*b*ξ + 2*b^2/D) + 3*b*U*J*τ^2/D) := by
      field_simp [hc.ne',hD.ne',hm0.ne']


theorem wheel_half_shifted_power (b : ℕ) {m : ℝ} (hm : 3 < m)
    (hb : 6*(b:ℝ) ≤ m) : m^b/2 ≤ (m-3)^b := by
  have hm0 : 0 < m := by linarith
  have h := (binomial_decay_bounds b (show 0 ≤ 3/m by positivity)
    ((div_le_iff₀ hm0).mpr (by linarith))).2
  have hb' : (b:ℝ)*(3/m) ≤ 1/2 := by
    rw [show (b:ℝ)*(3/m) = (3*(b:ℝ))/m by ring]
    apply (div_le_iff₀ hm0).mpr
    linarith
  have hr : 1/2 ≤ (1-3/m)^b := by linarith
  rw [show 1-3/m = (m-3)/m by field_simp [hm0.ne'],div_pow] at hr
  exact (le_div_iff₀ (pow_pos hm0 _)).mp hr |>.trans_eq' (by ring)

noncomputable def normalizedWheelJump (r : ℕ) : ℝ :=
  6*((r+3:ℕ):ℝ)*2^(r+2)

theorem wheel_budget_scales {r Δ : ℕ} {c m D Y : ℝ}
    (hc : 0 < c) (hm : 3 < m) (hD : 0 < D)
    (hmB : 6*((2*(r+3):ℕ):ℝ) ≤ m) (hΔ : (Δ:ℝ) ≤ 2*D)
    (hScale : D^(r+3) = c*m^(2*(r+3))) (hY : Y ≤ 2*D^(r+3)) :
    Y/(m-3)^(2*(r+3)) ≤ 4*c ∧
    wheelLossCap r Δ/(m-3)^(2*(r+3)) ≤ normalizedWheelJump r*c/D := by
  have hq := wheel_half_shifted_power (2*(r+3)) hm hmB
  have hq0 : 0 < (m-3)^(2*(r+3)) := pow_pos (sub_pos.mpr hm) _
  constructor
  · apply (div_le_iff₀ hq0).mpr
    have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ 4*c by positivity)
    rw [hScale] at hY
    linarith
  · apply (div_le_iff₀ hq0).mpr
    have hjump : 0 ≤ normalizedWheelJump r*c/D := by unfold normalizedWheelJump; positivity
    have hnum : wheelLossCap r Δ ≤ 3*((r+3:ℕ):ℝ)*(2*D)^(r+2) := by
      unfold wheelLossCap
      push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hΔ _) (by positivity)
    refine hnum.trans ?_
    have heq : 3*((r+3:ℕ):ℝ)*(2*D)^(r+2) =
        (normalizedWheelJump r*c/D)*(m^(2*(r+3))/2) := by
      unfold normalizedWheelJump
      rw [mul_pow]
      have hh : D^(r+2)*D = c*m^(2*(r+3)) := (pow_succ D (r+2)).symm.trans hScale
      calc
        _ = (6*((r+3:ℕ):ℝ)*2^(r+2))*(D^(r+2)*D)/D/2 := by
          field_simp [hD.ne']
          ring
        _ = _ := by rw [hh]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hq hjump

noncomputable def wheelGlobalRate (r : ℕ) (τ M D ξ : ℝ) : ℝ :=
  let b : ℝ := (2*(r+3):ℕ)
  τ*4*(3*b^2/M + 4*b*ξ + 2*b^2/D) +
    3*b*4*normalizedWheelJump r*τ^2/D

theorem wheel_budget_log_sum (r n : ℕ) (Δ : ℕ → ℕ) (D ξ : ℕ → ℝ)
    {τ c m₀ M d η : ℝ} (hτ : 0 ≤ τ) (hc : 0 < c)
    (hmf : 0 < m₀-3*(n:ℝ)) (hM : 0 < M) (hd : 0 < d) (hη : 0 ≤ η)
    (hStep : ∀ i < n,
      let m := m₀-3*(i:ℝ)
      3 < m ∧ M ≤ m ∧ d ≤ D i ∧ 0 ≤ ξ i ∧ ξ i ≤ 1/2 ∧ ξ i ≤ η ∧
      6*((2*(r+3):ℕ):ℝ) ≤ m ∧ (Δ i:ℝ) ≤ 2*D i ∧
      (D i)^(r+3) = c*m^(2*(r+3))) :
    (∑ i ∈ Finset.range n,
      wheelScoreBudget r (τ/c) (m₀-3*(i:ℝ)) (D i) (ξ i) (2*(D i)^(r+3)) (Δ i)) ≤
      wheelGlobalRate r τ M d η * (Real.log m₀-Real.log (m₀-3*(n:ℝ))) := by
  let b : ℝ := (2*(r+3):ℕ)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hJ : 0 ≤ normalizedWheelJump r := by unfold normalizedWheelJump; positivity
  have hP : 0 ≤ wheelGlobalRate r τ M d η := by unfold wheelGlobalRate; positivity
  calc
    _ ≤ ∑ i ∈ Finset.range n, wheelGlobalRate r τ M d η * (3/(m₀-3*(i:ℝ))) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hm,hmm,hdd,hξ,hξ2,hξη,hmB,hΔ,hscale⟩ := hStep i (Finset.mem_range.mp hi)
      let m := m₀-3*(i:ℝ)
      have hm0 : 0 < m := by change 3 < m at hm; linarith
      have hD : 0 < D i := hd.trans_le hdd
      have h2 : 0 ≤ 2*(D i)^(r+3) := by positivity
      have hs := wheel_budget_scales hc hm hD hmB hΔ hscale
        (le_refl (2*(D i)^(r+3)))
      have hh := wheel_budget_relative hτ hc hm hD hξ hξ2 h2 (by norm_num) hJ hs.1 hs.2
      refine hh.trans ?_
      rw [mul_comm (wheelGlobalRate _ _ _ _ _) _]
      apply mul_le_mul_of_nonneg_left _ (show 0 ≤ 3/m by positivity)
      unfold wheelGlobalRate
      change τ*4*(3*b^2/m + 4*b*ξ i + 2*b^2/D i) + 3*b*4*normalizedWheelJump r*τ^2/D i ≤ _
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (add_le_add
          (div_le_div_of_nonneg_left (by positivity) hM hmm)
          (mul_le_mul_of_nonneg_left hξη (by positivity)))
          (div_le_div_of_nonneg_left (by positivity) hd hdd)
      · exact div_le_div_of_nonneg_left (by positivity) hd hdd
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (tracking_reciprocal_edge_sum m₀ n hmf) hP

/-- Upper first-exit estimate needed by the dyadic trace: the denominator
is a fixed deterministic accepted-index edge mass, but the eligible
triangles and all wheel configurations are those of the actual chain. -/
theorem wheel_tracking_relative_upper
    {N r hub n : ℕ} (all : Finset (WheelEmbedding N r hub)) (T : Finset Offer)
    (stop : TrackingState → Prop) (D ξ : ℕ → ℝ) (Δ : ℕ → ℕ)
    (s : TrackingState) (h0 : s.index = 0)
    {τ c m₀ M d δ η : ℝ} (hτ : 0 ≤ τ) (hc : 0 < c)
    (hmf : 0 < m₀-3*(n:ℝ)) (hM : 0 < M) (hd : 0 < d) (hδ : 0 ≤ δ)
    (hη : η ≤ 1) (hτd : τ*normalizedWheelJump r ≤ d)
    (hStep : ∀ i < n,
      let m := m₀-3*(i:ℝ)
      3 < m ∧ M ≤ m ∧ d ≤ D i ∧ 0 ≤ ξ i ∧ ξ i ≤ 1/2 ∧ ξ i ≤ δ ∧
      6*((2*(r+3):ℕ):ℝ) ≤ m ∧ (Δ i:ℝ) ≤ 2*D i ∧ 1 ≤ Δ i ∧
      2*((2*(r+3):ℕ):ℝ) ≤ D i ∧ (D i)^(r+3) = c*m^(2*(r+3)))
    (hInit : normalizedMotif all wheelRequired (fun i => m₀-3*(i:ℝ)) (2*(r+3)) s ≤ c)
    (hState : ∀ z, ¬stop z → z.index < n →
      z.graph.Nodup ∧ (m₀-3*(z.index:ℝ)) = (z.graph.toFinset.card:ℝ) ∧
      (∀ e ∈ z.graph.toFinset, e.1 ≠ e.2) ∧
      (∀ t, Eligible z.graph t → t ∈ T) ∧
      (∀ e ∈ z.graph.toFinset,
        |((edgeHitChoices (liveProposals T z.graph) e).card : ℝ)-D z.index| ≤ ξ z.index*D z.index ∧
        (edgeHitChoices (liveProposals T z.graph) e).card ≤ Δ z.index)) :
    let mass := fun i : ℕ => m₀-3*(i:ℝ)
    trackingHit T ∅ (fun z => stop z ∨ n ≤ z.index)
      (fun z => z.index ≤ n ∧ (1+η)*c ≤ normalizedMotif all wheelRequired mass (2*(r+3)) z) n s ≤
      Real.exp (-τ*η + wheelGlobalRate r τ M d δ * (Real.log m₀-Real.log (m₀-3*(n:ℝ)))) := by
  dsimp only
  let mass := fun i : ℕ => m₀-3*(i:ℝ)
  let Ymax := fun i : ℕ => 2*(D i)^(r+3)
  let b := 2*(r+3)
  have hhθ : 0 ≤ τ/c := div_nonneg hτ hc.le
  have hnum (i : ℕ) (hi : i<n) :
      3 < mass i ∧ mass (i+1) = mass i-3 ∧
      0 < D i ∧ 0 ≤ ξ i ∧ ξ i < 1 ∧ 0 ≤ Ymax i ∧
      (b:ℝ) ≤ (1-ξ i)*D i ∧ 0 < wheelLossCap r (Δ i) ∧
      (τ/c)*wheelLossCap r (Δ i) ≤ (mass i-3)^b := by
    obtain ⟨hm,_,hdd,hξ,hξ2,_,hmB,hΔ,hΔpos,hDB,hScale⟩ := hStep i hi
    have hD : 0 < D i := hd.trans_le hdd
    have hY0 : 0 ≤ Ymax i := by unfold Ymax; positivity
    have hs := wheel_budget_scales hc hm hD hmB hΔ hScale (le_refl (Ymax i))
    refine ⟨hm,by simp [mass,Nat.cast_add]; ring,hD,hξ,by linarith,hY0,?_,?_,?_⟩
    · have hδ := mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 1-ξ i by linarith) hD.le
      change 2*(b:ℝ) ≤ D i at hDB
      linarith
    · have hpos : 0 < Δ i := by omega
      unfold wheelLossCap; positivity
    · apply (div_le_one (pow_pos (sub_pos.mpr hm) b)).mp
      calc
        (τ/c)*wheelLossCap r (Δ i)/(mass i-3)^b =
            (τ/c)*(wheelLossCap r (Δ i)/(mass i-3)^b) := by ring
        _ ≤ (τ/c)*(normalizedWheelJump r*c/D i) := mul_le_mul_of_nonneg_left hs.2 hhθ
        _ = τ*normalizedWheelJump r/D i := by field_simp [hc.ne']
        _ ≤ 1 := (div_le_one hD).mpr (hτd.trans hdd)
  have hState' (z : TrackingState) (hz : ¬stop z) (hi : z.index < n)
      (hscore : (1:ℝ)*normalizedMotif all wheelRequired mass b z < (1+η)*c) :
      z.graph.Nodup ∧ mass z.index = (z.graph.toFinset.card:ℝ) ∧
      (∀ e ∈ z.graph.toFinset, e.1 ≠ e.2) ∧
      (∀ t, Eligible z.graph t → t ∈ T) ∧
      ((motifLive all wheelRequired z.graph).card : ℝ) ≤ Ymax z.index ∧
      (∀ e ∈ z.graph.toFinset,
        |((edgeHitChoices (liveProposals T z.graph) e).card : ℝ)-D z.index| ≤ ξ z.index*D z.index ∧
        (edgeHitChoices (liveProposals T z.graph) e).card ≤ Δ z.index) := by
    obtain ⟨hN,hm,hno,hpool,hC⟩ := hState z hz hi
    obtain ⟨hm',_,_,_,_,_,_,_,_,_,hScale⟩ := hStep z.index hi
    have p : 0 < (mass z.index)^b := by
      apply pow_pos
      change 3 < mass z.index at hm'
      linarith
    refine ⟨hN,hm,hno,hpool,?_,hC⟩
    simp only [one_mul,normalizedMotif] at hscore
    have hh := (div_lt_iff₀ p).mp hscore
    have hu := mul_le_mul_of_nonneg_right hη hc.le
    have hv := mul_le_mul_of_nonneg_right
      (show (1+η)*c ≤ 2*c by linarith) p.le
    change ((motifLive all wheelRequired z.graph).card:ℝ) ≤ 2*(D z.index)^(r+3)
    rw [hScale,← mul_assoc]
    exact hh.le.trans hv
  have h := wheel_tracking_first_exit all T stop mass D ξ Ymax Δ (τ/c) ((1+η)*c) 1
    hhθ (by norm_num) n s h0 hnum hState'
  simp only [one_mul] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hSum := wheel_budget_log_sum r n Δ D ξ hτ hc hmf hM hd hδ
    (fun i hi => by
      obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,_,_,hj⟩ := hStep i hi
      exact ⟨ha,hb,hc,hd,he,hf,hg,hh,hj⟩)
  have hs0 : -(τ/c)*((1+η)*c-normalizedMotif all wheelRequired mass b s) ≤ -τ*η := by
    have hh : η*c ≤ (1+η)*c-normalizedMotif all wheelRequired mass b s := by
      change normalizedMotif all wheelRequired mass b s ≤ c at hInit
      linarith
    have hh' := mul_le_mul_of_nonneg_left hh hhθ
    have he : τ/c*(η*c) = τ*η := by field_simp [hc.ne']
    rw [he] at hh'
    linarith
  exact add_le_add hs0 hSum

end JSP960.BookPrivateCavity


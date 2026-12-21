module

public import BookPrivateCavityWheelTailChoice
public import BookPrivateCavityWheelInitial
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem wheel_card_le_power (N r u : ℕ) (g : Graph) :
    (motifLive (Finset.univ : Finset (WheelEmbedding N r u)) wheelRequired g).card ≤ N^(r+3) := by
  classical
  let S := (motifLive (Finset.univ : Finset (WheelEmbedding N r u)) wheelRequired g)
  let f (x : S) : Fin (r+3) → Fin N := x.1.rim
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    have h' : a.1.rim = b.1.rim := DFunLike.ext' h
    obtain ⟨⟨a,ha⟩,hma⟩ := a
    obtain ⟨⟨b,hb⟩,hmb⟩ := b
    dsimp at h'
    subst b
    rfl
  simpa using Fintype.card_le_of_injective f hi

noncomputable def wheelCutMass (m₀ : ℝ) (i : ℕ) : ℝ := m₀-3*(i:ℝ)

noncomputable def wheelCutDensity (N : ℕ) (m₀ : ℝ) (i : ℕ) : ℝ :=
  (N:ℝ)*(wheelCutMass m₀ i/m₀)^2

noncomputable def wheelCutCoefficient (N r : ℕ) (m₀ : ℝ) : ℝ :=
  (N:ℝ)^(r+3)/m₀^(2*(r+3))

theorem wheelCutDensity_power (N r : ℕ) (m₀ : ℝ) (i : ℕ) :
    wheelCutDensity N m₀ i^(r+3) = wheelCutCoefficient N r m₀ *
      wheelCutMass m₀ i^(2*(r+3)) := by
  unfold wheelCutDensity wheelCutCoefficient
  rw [mul_pow,div_pow,div_pow,← pow_mul,← pow_mul]
  ring

/-- Simultaneous upper wheels of every requested length and center on
the common true trajectory. There is no union over accepted times:
each witness is already a maximal-in-time event. -/
theorem wheel_upper_joint_horizon
    (N n R : ℕ) (T : Finset Offer) (stop : TrackingState → Prop)
    (ξ : ℕ → ℝ) (Δ : ℕ → ℕ) (s : TrackingState) (h0 : s.index = 0)
    {m₀ M d δ η L q : ℝ} (hN : 0 < N) (hmf : 0 < wheelCutMass m₀ n)
    (hM : 0 < M) (hd : 0 < d) (hδ : 0 ≤ δ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hL : 1 ≤ L) (hlog : Real.log m₀-Real.log (wheelCutMass m₀ n) ≤ L)
    (hFitM : 6*((2*(R+3):ℕ):ℝ) ≤ M) (hFitD : 2*((2*(R+3):ℕ):ℝ) ≤ d)
    (hStep : ∀ i < n,
      M ≤ wheelCutMass m₀ i ∧ d ≤ wheelCutDensity N m₀ i ∧
      0 ≤ ξ i ∧ ξ i ≤ 1/2 ∧ ξ i ≤ δ ∧
      1 ≤ Δ i ∧ (Δ i:ℝ) ≤ 2*wheelCutDensity N m₀ i)
    (hBias : ∀ r ≤ R, wheelLinearConstant r M d δ * L ≤ η/4)
    (hTail : ∀ r ≤ R, 8*wheelQuadraticConstant r*L*(q*Real.log N) ≤ d*η^2)
    (hState : ∀ z, ¬stop z → z.index < n →
      z.graph.Nodup ∧ wheelCutMass m₀ z.index = (z.graph.toFinset.card:ℝ) ∧
      (∀ e ∈ z.graph.toFinset, e.1 ≠ e.2) ∧
      (∀ t, Eligible z.graph t → t ∈ T) ∧
      (∀ e ∈ z.graph.toFinset,
        |((edgeHitChoices (liveProposals T z.graph) e).card : ℝ)-wheelCutDensity N m₀ z.index|
          ≤ ξ z.index*wheelCutDensity N m₀ z.index ∧
        (edgeHitChoices (liveProposals T z.graph) e).card ≤ Δ z.index)) :
    trackingHit T ∅ (fun z => stop z ∨ n ≤ z.index)
      (fun z => ∃ (u : Fin N) (r : ℕ), r ≤ R ∧ z.index ≤ n ∧
        (1+η)*(wheelCutDensity N m₀ z.index)^(r+3) ≤
        ((motifLive (Finset.univ : Finset (WheelEmbedding N r u.1))
          wheelRequired z.graph).card:ℝ)) n s ≤
      (N:ℝ)*(R+1:ℕ)*(N:ℝ)^(-q) := by
  classical
  let I : Finset (Fin N × ℕ) := Finset.univ ×ˢ Finset.range (R+1)
  let stop' := fun z => stop z ∨ n ≤ z.index
  let D := wheelCutDensity N m₀
  let m := wheelCutMass m₀
  let P (i : Fin N × ℕ) (z : TrackingState) :=
    z.index ≤ n ∧ (1+η)*(D z.index)^(i.2+3) ≤
      ((motifLive (Finset.univ : Finset (WheelEmbedding N i.2 i.1.1))
        wheelRequired z.graph).card:ℝ)
  have hm₀ : 0 < m₀ := by unfold wheelCutMass at hmf; linarith [show (0:ℝ) ≤ n by positivity]
  have hPoint (u : Fin N) (r : ℕ) (hr : r ≤ R) :
      trackingHit T ∅ stop' (P (u,r)) n s ≤ (N:ℝ)^(-q) := by
    let c := wheelCutCoefficient N r m₀
    have hc : 0 < c := by unfold c wheelCutCoefficient; positivity
    obtain ⟨τ,hτ,hτd,hTilt⟩ := wheel_tilt_polynomial_tail r hM hd hδ hη0 hη1 hL hlog
      (hBias r hr) (show (0:ℝ) < N by exact_mod_cast hN) (hTail r hr)
    let A : Finset (WheelEmbedding N r u.1) := Finset.univ
    let Q (z : TrackingState) := z.index ≤ n ∧
      (1+η)*c ≤ normalizedMotif A wheelRequired m (2*(r+3)) z
    have hPQ (z : TrackingState) (hz : P (u,r) z) : Q z := by
      refine ⟨hz.1,?_⟩
      have hmz : 0 < m z.index := by
        unfold m wheelCutMass
        unfold wheelCutMass at hmf
        have hh : (z.index:ℝ) ≤ n := by exact_mod_cast hz.1
        linarith
      unfold normalizedMotif
      apply (le_div_iff₀ (pow_pos hmz _)).mpr
      have hh := hz.2
      change (1+η)*(D z.index)^(r+3) ≤ _ at hh
      rw [wheelCutDensity_power] at hh
      rw [mul_assoc]
      exact hh
    have hscalar : ∀ i < n,
        3 < m i ∧ M ≤ m i ∧ d ≤ D i ∧ 0 ≤ ξ i ∧ ξ i ≤ 1/2 ∧ ξ i ≤ δ ∧
        6*((2*(r+3):ℕ):ℝ) ≤ m i ∧ (Δ i:ℝ) ≤ 2*D i ∧ 1 ≤ Δ i ∧
        2*((2*(r+3):ℕ):ℝ) ≤ D i ∧ (D i)^(r+3) = c*(m i)^(2*(r+3)) := by
      intro i hi
      obtain ⟨hMi,hdi,hξ0,hξ1,hξδ,hΔ1,hΔ2⟩ := hStep i hi
      have hr' : (((2*(r+3):ℕ):ℝ)) ≤ (((2*(R+3):ℕ):ℝ)) := by exact_mod_cast (show 2*(r+3) ≤ 2*(R+3) by omega)
      have hB : (6:ℝ) ≤ ((2*(r+3):ℕ):ℝ) := by exact_mod_cast (show 6 ≤ 2*(r+3) by omega)
      refine ⟨?_,hMi,hdi,hξ0,hξ1,hξδ,?_,hΔ2,hΔ1,?_,wheelCutDensity_power N r m₀ i⟩
      · linarith
      · linarith
      · linarith
    have hInit : normalizedMotif A wheelRequired m (2*(r+3)) s ≤ c := by
      unfold normalizedMotif c wheelCutCoefficient
      rw [show m s.index = m₀ by simp [m,wheelCutMass,h0]]
      exact div_le_div_of_nonneg_right (by exact_mod_cast wheel_card_le_power N r u.1 s.graph)
        (by positivity)
    have H := wheel_tracking_relative_upper A T stop D ξ Δ s h0 hτ hc hmf hM hd hδ hη1
      hτd hscalar hInit hState
    exact (trackingHit_mono T ∅ stop' (P (u,r)) Q hPQ n s).trans (H.trans hTilt)
  have hU (z : TrackingState) :
      (∃ (u : Fin N) (r : ℕ), r ≤ R ∧ z.index ≤ n ∧
        (1+η)*(D z.index)^(r+3) ≤
        ((motifLive (Finset.univ : Finset (WheelEmbedding N r u.1)) wheelRequired z.graph).card:ℝ)) →
      ∃ i ∈ I, P i z := by
    rintro ⟨u,r,hr,hz,hp⟩
    exact ⟨(u,r),Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (by omega)⟩,hz,hp⟩
  refine (trackingHit_mono T ∅ stop' _ _ hU n s).trans ((trackingHit_union I T ∅ stop' P n s).trans ?_)
  calc
    _ ≤ ∑ _i ∈ I, (N:ℝ)^(-q) := by
      apply Finset.sum_le_sum
      intro i hi
      have hr₁ := Finset.mem_range.mp (Finset.mem_product.mp hi).2
      exact hPoint i.1 i.2 (by omega)
    _ = _ := by simp [I,nsmul_eq_mul]

end JSP960.BookPrivateCavity


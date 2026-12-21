module

public import RemovalTerminalLawEarlyTrackingTriangle
public import RemovalTerminalLawEarlyTrackingInducedSum
public import RemovalTerminalLawEarlyTrackingNormalized
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq Offer

set_option maxHeartbeats 600000 in
/-- Actual conditional large-step noise for Q/p³. Use a normalized loss
variable supported on [0,3]; no joint independence is assumed. -/
theorem actual_triangle_centered_mgf (T : Finset Offer) (g : Graph)
    (hnd : g.Nodup) (hA : (liveProposals T g).Nonempty)
    (U p ε : ℝ) (hU : 0 < U) (hp : 0 < p)
    (hcodeg : ∀ e ∈ g, ((trackingWedges T g e).card:ℝ) ≤ U)
    (hε : |ε*U/p^3| ≤ 1/3) :
    let A := liveProposals T g;
    let X (u : Offer) := ((A.card:ℝ)-((liveProposals T (removeOffer g u)).card:ℝ));
    let d := (∑ u ∈ A, X u)/(A.card:ℝ);
    (∑ u ∈ A, Real.exp (ε*(X u-d)/p^3))/(A.card:ℝ) ≤ Real.exp (9*(ε*U/p^3)^2) := by
  let A := liveProposals T g
  let X (u : Offer) := ((A.card:ℝ)-((liveProposals T (removeOffer g u)).card:ℝ))
  let d := (∑ u ∈ A, X u)/(A.card:ℝ)
  let Y (u : Offer) := X u/U
  let d₀ := (∑ u ∈ A, Y u)/(A.card:ℝ)
  let θ := ε*U/p^3
  have hY (u : Offer) (hu : u∈A) : 0 ≤ Y u ∧ Y u≤3 := by
    have h := actual_triangle_loss_range T g hnd u hu U hcodeg
    exact ⟨div_nonneg h.1 hU.le,(div_le_iff₀ hU).mpr h.2⟩
  have hm : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hd : d₀=d/U := by
    dsimp [d₀,Y,d]
    rw [← Finset.sum_div,div_right_comm]
  have hd₀ : 0 ≤ d₀ ∧ d₀≤3 := by
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun u hu => (hY u hu).1) hm.le
    · apply (div_le_iff₀ hm).mpr
      calc
        _ ≤ ∑ _u ∈ A, (3:ℝ) := Finset.sum_le_sum fun u hu => (hY u hu).2
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  have h := bounded_three_average_mgf A hA Y hY θ
  change (∑ u ∈ A, Real.exp (θ*(Y u-d₀)))/(A.card:ℝ) ≤
    Real.exp (trackedPsi θ*d₀) at h
  change (∑ u ∈ A, Real.exp (ε*(X u-d)/p^3))/(A.card:ℝ) ≤ _
  have he (u : Offer) : θ*(Y u-d₀)=ε*(X u-d)/p^3 := by
    rw [hd]
    dsimp [Y,θ]
    field_simp [hU.ne',hp.ne']

  simp_rw [he] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hψ := trackedPsi_le_square θ hε
  exact (mul_le_mul_of_nonneg_right hψ hd₀.1).trans (by
    have H := mul_le_mul_of_nonneg_left hd₀.2 (show 0 ≤ 3*θ^2 by positivity)
    linarith only [H])

/-- At an accepted phase the live-codegree envelope U=K p_i² yields a
full-window normalized triangle noise cost at most 96 θ² K² m₀/p_final.
This is distinct from the (quadratic) drift budget. -/
theorem actual_triangle_noise_budget (m₀ K θ : ℝ) (n : ℕ)
    (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(n:ℝ)) :
    let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀;
    (∑ i ∈ Finset.range n, 9*(θ*K*(p i)^2/(p (i+1))^3)^2) ≤
      96*θ^2*K^2*m₀/p n := by
  let m (i : ℕ) := m₀-3*(i:ℝ)
  let p (i : ℕ) := m i/m₀
  have hmn : 0 < m n := by dsimp [m]; linarith
  have hpn : 0 < p n := div_pos hmn hm₀
  have hstep (i : ℕ) (hi : i∈Finset.range n) :
      9*(θ*K*(p i)^2/(p (i+1))^3)^2 ≤ 144*θ^2*K^2*m₀^2/(m (i+1))^2 := by
    have hs : ((i+1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have h3 : 3 ≤ m (i+1) := by dsimp [m]; linarith
    have hpos : 0 < m (i+1) := by linarith
    have hi' : m i = m (i+1)+3 := by dsimp [m];push_cast;ring
    have hprev : p i ≤ 2*p (i+1) := by
      have hh : m i ≤ 2*m (i+1) := by linarith
      exact (div_le_div_of_nonneg_right hh hm₀.le).trans_eq (by ring)
    have hpi : 0 ≤ p i := div_nonneg (by linarith) hm₀.le
    have hpj : 0 < p (i+1) := div_pos hpos hm₀
    have hpow : (p i)^4 ≤ (2*p (i+1))^4 := pow_le_pow_left₀ hpi hprev _
    have haux (P Q : ℝ) (hQ : 0 < Q) (hpow : P^4 ≤ (2*Q)^4) :
        9*(θ*K*P^2/Q^3)^2 ≤ 144*θ^2*K^2/Q^2 := by
      have he : 9*(θ*K*P^2/Q^3)^2 = 9*θ^2*K^2/Q^6*P^4 := by
        field_simp [hQ.ne']

      rw [he]
      have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 9*θ^2*K^2/Q^6 by positivity)
      refine h.trans_eq ?_
      field_simp [hQ.ne']
      ring
    refine (haux (p i) (p (i+1)) hpj hpow).trans_eq ?_
    change 144*θ^2*K^2/(m (i+1)/m₀)^2 = _
    rw [div_pow,div_div_eq_mul_div]
  change (∑ i ∈ Finset.range n, 9*(θ*K*(p i)^2/(p (i+1))^3)^2) ≤ _
  refine (Finset.sum_le_sum hstep).trans ?_
  have hsum' : (∑ i ∈ Finset.range n, 144*θ^2*K^2*m₀^2/(m (i+1))^2) =
      (144*θ^2*K^2*m₀^2)*(∑ i ∈ Finset.range n, 1/(m (i+1))^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum']
  have hsum := induced_reciprocal_square_sum m₀ n hm
  have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 144*θ^2*K^2*m₀^2 by positivity)
  refine h.trans ?_
  change (144*θ^2*K^2*m₀^2)*((2/3)*(1/m n-1/m₀)) ≤ 96*θ^2*K^2*m₀/p n
  have he : 96*θ^2*K^2*m₀/p n = 96*θ^2*K^2*m₀^2/m n := by
    change _/(m n/m₀) = _
    rw [div_div_eq_mul_div]
    ring
  rw [he]
  have hn : 0 ≤ 96*θ^2*K^2*m₀^2/m₀ := by positivity
  have heq : (144*θ^2*K^2*m₀^2)*((2/3)*(1/m n-1/m₀)) =
      96*θ^2*K^2*m₀^2/m n - 96*θ^2*K^2*m₀^2/m₀ := by ring
  rw [heq]
  exact sub_le_self _ hn

end JSP960.RemovalTerminalLaw

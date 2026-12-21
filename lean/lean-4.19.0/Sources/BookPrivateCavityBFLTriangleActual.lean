module

public import BookPrivateCavityBFLTriangleNumeric
public import RemovalTerminalLawEarlyTrackingBFLRoleQControl
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess
open scoped Topology

theorem eventually_two_exp_rpow_le_rpow {u : ℝ} (hu : 0<u) (k : ℝ) :
    ∀ᶠ x : ℝ in atTop, 2*exp (-(x^u/131072))≤x^(-k) := by
  have H := (isLittleO_exp_neg_mul_rpow_atTop (show (0:ℝ)<1/131072 by norm_num) (-k/u)).bound
    (show (0:ℝ)<1/2 by norm_num)
  have H' := (tendsto_rpow_atTop hu).eventually H
  filter_upwards [H',eventually_gt_atTop (0:ℝ)] with x h hx
  rw [Real.norm_of_nonneg (exp_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hx.le _) _),
    ← Real.rpow_mul hx.le, show u*(-k/u) = -k by field_simp] at h
  have he : -(x^u/131072)= -(1/131072:ℝ)*x^u := by ring
  rw [he]
  linarith only [h]

set_option maxHeartbeats 1500000 in
theorem eventually_bflTriangle_horizon_actual {a γ b C : ℝ}
    (ha : 0<a) (hag : a<γ) (hgb : a+γ<2*b) (hb : b<1/2)
    (hC : 0≤C) (k : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (T : Finset Offer) (stop : TrackingState→Prop)
      (m₀ : ℝ) (n : ℕ) (s : TrackingState),
      let x := (N:ℝ)
      let m (i : ℕ) := m₀-3*(i:ℝ)
      let p (i : ℕ) := m i/m₀
      let p₀ := x^(b-1/2)
      let z := x^(-γ)*p₀
      let ξ := x^(-a)*z/p n
      let δ := C*z/p n
      0<m₀ → 3≤m n → x^2/4≤m₀ → p₀≤p n → Real.log m₀-Real.log (m n)≤2*Real.log x →
      s.index=0 → ((liveProposals T s.graph).card:ℝ)=m₀*(x-2)/3 →
      (∀ w, ¬stop w → w.index<n → (liveProposals T w.graph).Nonempty →
        w.graph.Nodup ∧ (w.graph.toFinset.card:ℝ)=m w.index ∧
        ∀ e∈w.graph, |((trackingWedges T w.graph e).card:ℝ)-x*((w.graph.toFinset.card:ℝ)/m₀)^2|≤
          δ*(x*((w.graph.toFinset.card:ℝ)/m₀)^2)) →
      trackingHit T ∅ (fun w => stop w ∨ n≤w.index)
        (fun w => w.index≤n ∧ 2*ξ*x*m₀/3 ≤
          |((liveProposals T w.graph).card:ℝ)/(p w.index)^3-m₀*x/3|) n s ≤ x^(-k) := by
  have hCast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hExp := hCast.eventually (eventually_bflTriangle_exp_at_density (C:=C) ha hag hgb)
  have hPoly := hCast.eventually (eventually_two_exp_rpow_le_rpow
    (show 0<1+2*b-2*(a+γ) by linarith) k)
  have hRound := hCast.eventually ((tendsto_rpow_atTop (show 0<1/2+b-a-γ by linarith)).eventually_ge_atTop 2)
  have hDelta := hCast.eventually ((tendsto_rpow_atTop (show 0<γ by linarith)).eventually_ge_atTop (2*C))
  filter_upwards [hExp,hPoly,hRound,hDelta,eventually_ge_atTop (2:ℕ)] with N hExpN hPolyN hRoundN hDeltaN hN
  intro T stop m₀ n s
  dsimp only
  intro hm₀ hm hmLower hpLower hLog hs hInit hGood
  let x : ℝ := N
  let m (i : ℕ) := m₀-3*(i:ℝ)
  let p (i : ℕ) := m i/m₀
  let p₀ := x^(b-1/2)
  let z := x^(-γ)*p₀
  let ξ := x^(-a)*z/p n
  let δ := C*z/p n
  let θ := ξ*p n/(4096*x)
  let A := ξ*x*m₀/3
  let B := (4/3)*m₀/(p n)^2+16*δ^2*x*m₀*(Real.log m₀-Real.log (m n))+24*x/p n
  let V := 384*θ^2*x^2*m₀/p n
  let ex := -(x^(1+2*b-2*(a+γ))/131072)
  let S (w : TrackingState) := ((liveProposals T w.graph).card:ℝ)/(p w.index)^3
  let E := m₀*x/3
  have hx : 0<x := by
    change (0:ℝ)<(N:ℝ)
    exact_mod_cast (show 0<N by omega)
  have hp₀ : 0<p₀ := by dsimp [p₀]; positivity
  have hp : 0<p n := hp₀.trans_le hpLower
  have hmass : m n ≤ m₀ := by dsimp [m]; linarith only [show 0≤(n:ℝ) by positivity]
  have hp1 : p n≤1 := (div_le_one hm₀).mpr hmass
  have hLow : x^2*p n/4≤m₀ := by
    refine le_trans ?_ hmLower
    have := mul_le_mul_of_nonneg_left hp1 (sq_nonneg x)
    linarith only [this]
  have hz : 0<z := by dsimp [z]; positivity
  have hZ : z/p n ≤ x^(-γ) := by
    dsimp [z]
    exact (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hpLower (Real.rpow_nonneg hx.le _))
  have hδ : δ≤1/2 := by
    have h := mul_le_mul_of_nonneg_left hZ hC
    have hh : C*x^(-γ)≤1/2 := by
      rw [Real.rpow_neg hx.le,←div_eq_mul_inv]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mpr (by linarith only [hDeltaN])
    have he : δ=C*(z/p n) := by dsimp [δ]; ring
    rw [he]
    exact h.trans hh
  have hlog₀ : 0≤Real.log m₀-Real.log (m n) := sub_nonneg.mpr
    (Real.log_le_log (by change 0<m₀-3*(n:ℝ); linarith only [hm]) hmass)
  have hBudget := hExpN (p n) m₀ _ hpLower hp1 hLow hlog₀ hLog
  change 0≤θ ∧ 24*θ*x≤p n ∧ -θ*A+θ*B+V≤ex at hBudget
  have hRoundA : 2*m₀/3≤A := by
    have hh : x^(1/2+b-a-γ) = x*(x^(-a)*z) := by
      dsimp [z,p₀]
      nth_rw 2 [← Real.rpow_one x]
      repeat rw [← Real.rpow_add hx]
      congr 1; ring
    have hξ : x^(-a)*z≤ξ := (le_div_iff₀ hp).mpr (by
      have h := mul_le_mul_of_nonneg_left hp1 (show 0≤x^(-a)*z by positivity)
      simpa only [mul_one] using h)
    rw [hh] at hRoundN
    have h := hRoundN.trans (mul_le_mul_of_nonneg_left hξ hx.le)
    dsimp [A]
    nlinarith only [mul_le_mul_of_nonneg_right h hm₀.le]
  have hStart : S s=m₀*(x-2)/3 := by
    dsimp [S,p,m]
    rw [hs]
    simp [hInit,hm₀.ne',x]
  have hP := actualTriangle_hit_from_codegree_guard T stop m₀ x δ θ (2*A+E) 1
    n s hm₀ hm hx hδ hBudget.1 (by norm_num) hs hBudget.2.1 hGood
  have hN' := actualTriangle_hit_from_codegree_guard T stop m₀ x δ θ (2*A-E) (-1)
    n s hm₀ hm hx hδ hBudget.1 (by norm_num) hs hBudget.2.1 hGood
  dsimp only at hP hN'
  simp only [one_mul] at hP
  simp only [neg_one_mul,neg_div] at hN'
  change _≤exp (-θ*((2*A+E)-S s)+θ*B+V) at hP
  change _≤exp (-θ*((2*A-E)-(-S s))+θ*B+V) at hN'
  have hP' : _ ≤ exp ex := hP.trans (exp_le_exp.mpr (by
    rw [hStart]
    have hh : A≤2*A+E-(m₀*(x-2)/3) := by dsimp [E]; linarith only [hRoundA,hm₀]
    have hnθ := mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr hBudget.1)
    exact (add_le_add_left (add_le_add_left hnθ (θ*B)) V).trans hBudget.2.2))
  have hN'' : _ ≤ exp ex := hN'.trans (exp_le_exp.mpr (by
    rw [hStart]
    have hh : A≤2*A-E-(-(m₀*(x-2)/3)) := by dsimp [E]; linarith only [hRoundA]
    have hnθ := mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr hBudget.1)
    exact (add_le_add_left (add_le_add_left hnθ (θ*B)) V).trans hBudget.2.2))
  have H := bflRole_Q_absolute_from_signed T (fun w => stop w ∨ n≤w.index) S E (2*A)
    (exp ex) n s hP' hN''
  have hEq : 2*A=2*ξ*x*m₀/3 := by dsimp [A]; ring
  rw [hEq] at H
  exact H.trans hPolyN

end JSP960.BookPrivateCavity


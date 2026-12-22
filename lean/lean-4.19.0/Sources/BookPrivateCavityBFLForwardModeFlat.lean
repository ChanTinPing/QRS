module

public import BookPrivateCavityBFLForwardPhysicalMode
public import BookPrivateCavityBFLForwardGateThreshold
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open scoped BigOperators

theorem physical_link_true_mode_flat (g : Graph) (os : Finset Offer)
    (hw : ∀ a∈os,Eligible g a) (D eps H : ℝ) (x : GraphVertex g)
    (k : ℕ) (hn : ∀ e : CutEdge g, e.1.1 ≠ e.1.2) (hD : 0 < D)
    (he : 0 ≤ eps) (he' : eps ≤ 1/4) (hH : 0 ≤ H)
    (hCount : ∀ e : CutEdge g, (((physicalCatalog g os hw).offers e).card:ℝ)/D ≤ H)
    (hC : ‖localLinkDiscrepancy (physicalTransition g os hw D)
      (graphLeft g) (graphRight g) x‖≤eps)
    (hU : H^(k+1) ≤ 2) (hL : 1/2 ≤ (1-eps)^(k+1))
    (hSmall : eps^(k+1) ≤ (Real.sqrt (incidenceDegree (graphLeft g) (graphRight g) x))⁻¹) :
    let A := localLinkOp (physicalTransition g os hw D) (graphLeft g) (graphRight g) x;
    ∃ z : EuclideanSpace ℝ (CutEdge g), ∃ ell : ℝ, ‖z‖=1 ∧ A z=ell•z ∧
      1-eps ≤ ell ∧ ell ≤ 1+eps ∧ ‖A-ell•averageProjection z‖≤eps ∧
      ∀ i, |z i|≤12*(Real.sqrt (incidenceDegree (graphLeft g) (graphRight g) x))⁻¹ := by
  let u := starUnitVector (graphLeft g) (graphRight g) x
  let b := (Real.sqrt (incidenceDegree (graphLeft g) (graphRight g) x))⁻¹
  obtain ⟨z,ell,hz,hEig,hEll,hHi,hCos,hE⟩ :=
    physical_link_true_mode g os hw D eps x hn he (by linarith) hC
  have hC' : (1/2:ℝ) ≤ |(inner ℝ z u:ℝ)| := by
    rw [real_inner_comm u z]
    have hh := sq_abs (inner ℝ u z:ℝ)
    change 1-2*eps ≤ (inner ℝ u z:ℝ)^2 at hCos
    nlinarith [abs_nonneg (inner ℝ u z:ℝ)]
  have hNz : (inner ℝ z u:ℝ)≠0 := by
    intro he0
    rw [he0,abs_zero] at hC'
    norm_num at hC'
  have hEllp : 0 < ell := by linarith
  have hb : 0 ≤ b := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hpw : (1/2:ℝ) ≤ ell^(k+1) :=
    hL.trans (pow_le_pow_left₀ (by linarith) hEll _)
  have hden : (1/4:ℝ) ≤ ell^(k+1)*|(inner ℝ z u:ℝ)| := by
    nlinarith only [mul_le_mul hpw hC' (by norm_num : (0:ℝ)≤1/2) (by positivity)]
  refine ⟨z,ell,hz,hEig,hEll,hHi,hE,?_⟩
  intro i
  have hbnd := physical_link_true_mode_sup g os hw D eps H ell x z hn hD hH hEllp
    hCount hz hEig hE hNz k i
  refine hbnd.trans ((div_le_iff₀ (by linarith only [hden])).mpr ?_)
  have hN : H^(k+1)*b+eps^(k+1)≤3*b := by
    have h := mul_le_mul_of_nonneg_right hU hb
    change eps^(k+1) ≤ b at hSmall
    linarith only [h,hSmall]
  have hB := mul_le_mul_of_nonneg_left hden (show 0≤12*b by positivity)
  change H^(k+1)*b+eps^(k+1) ≤ (12*b)*(ell^(k+1)*|(inner ℝ z u:ℝ)|)
  linarith only [hN,hB]

end JSP960.BookPrivateCavity


namespace JSP960.BookPrivateCavity
open Filter Set
open scoped Topology

theorem eventually_link_mode_flat_budget (k : ℕ) {gamma : ℝ} (hgamma : 0 < gamma)
    (hk : 1/2 ≤ gamma*((k+1:ℕ):ℝ)) :
    ∀ᶠ N : ℝ in atTop, ∀ m eps H : ℝ,
      0 < m → m ≤ N → 0 ≤ eps → eps ≤ N^(-gamma) → 0 ≤ H → H ≤ 1+eps →
      eps ≤ 1/4 ∧ H^(k+1) ≤ 2 ∧ 1/2 ≤ (1-eps)^(k+1) ∧
      eps^(k+1) ≤ (Real.sqrt m)⁻¹ := by
  have L := tendsto_rpow_neg_atTop hgamma
  have Lplus : Tendsto (fun N : ℝ => (1+N^(-gamma))^(k+1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)).add L).pow (k+1)
  have Lminus : Tendsto (fun N : ℝ => (1-N^(-gamma))^(k+1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)).sub L).pow (k+1)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    L.eventually (eventually_le_nhds (show (0:ℝ)<1/4 by norm_num)),
    Lplus.eventually (eventually_le_nhds (show (1:ℝ)<2 by norm_num)),
    Lminus.eventually (eventually_ge_nhds (show (1/2:ℝ)<1 by norm_num))] with N hN hQ hU hL
  intro m eps H hm hM h0 he hH hHH
  have hn : 0 < N := by linarith
  change N^(-gamma) ≤ 1/4 at hQ
  change (1+N^(-gamma))^(k+1) ≤ 2 at hU
  change 1/2 ≤ (1-N^(-gamma))^(k+1) at hL
  have hd := he.trans hQ
  refine ⟨hd,(pow_le_pow_left₀ hH (hHH.trans (add_le_add_right he _)) _).trans hU,
    hL.trans (pow_le_pow_left₀ (by linarith) (sub_le_sub_left he 1) _),?_⟩
  refine (pow_le_pow_left₀ h0 he _).trans ?_
  rw [← Real.rpow_natCast (N^(-gamma)),← Real.rpow_mul hn.le]
  have hh : N^(-gamma*((k+1:ℕ):ℝ)) ≤ N^(-(1/2:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hk])
  rw [Real.rpow_neg hn.le,← Real.sqrt_eq_rpow] at hh
  exact hh.trans ((inv_le_inv₀ (Real.sqrt_pos.mpr hn) (Real.sqrt_pos.mpr hm)).mpr
    (Real.sqrt_le_sqrt hM))

end JSP960.BookPrivateCavity


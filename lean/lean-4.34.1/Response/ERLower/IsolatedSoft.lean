module

public import Response.ERLower.SoftWindow
@[expose] public section

open Real Response.ER MeasureTheory
noncomputable section
namespace Response.ERLower
variable {k : ℕ} {d : ℝ} {P : Law}

theorem pairAbsence_nonneg (hd : 0 ≤ d) (hk : 2 ≤ k) :
    0 ≤ pairAbsence k d P := by
  unfold pairAbsence
  apply tsum_nonneg
  intro j
  apply mul_nonneg (mass_nonneg hd j)
  exact integral_nonneg (fun u => div_nonneg
    (avoiding_bounds hk _ (inputs_mem u)).2.1 (z_pos hk u).le)

/-- A uniform numeric bound on both actual one-star inputs needed for
isolated soft mass. The hypothesis on the scalar law is just the
small-mean ball already used by the variational optimizer. -/
theorem soft_readouts (h : SoftWindow ((k:ℝ)-1) d) (hs : wild P ≤ 1/((k:ℝ)-1)) :
    0.498/((k:ℝ)-1) ≤ wild (transform
      (show 2 ≤ k by
        have hh := h.size
        have hh' : (2:ℝ) ≤ k := by linarith
        exact_mod_cast hh') (window_small_d h).1 P) ∧
    pairAbsence k d P ≤ 3/((k:ℝ)-1)^3 := by
  let x : ℝ := k
  let m : ℝ := x-1
  have hxm : x = m+1 := by unfold m; ring
  have hm : 100000000000000 ≤ m := h.size
  have hm0 : 0 < m := by linarith
  have hx0 : 0 < x := by linarith
  have hxb : 0 ≤ x-2 := by linarith
  have hk : 3 ≤ k := by
    have h : (3:ℝ) ≤ k := by change (3:ℝ) ≤ x; linarith
    exact_mod_cast h
  have hd := (window_small_d h).1
  have ha := window_soft_main h
  have hb := window_absence_main h hs
  rw [← hxm] at hb
  have hc := window_absence_aux h hs
  change exp (-2*d*(1-wild P)/x) ≤ 2/m^4 at hb
  change exp (-d*(1-2*wild P)/m) ≤ 2/m^2 at hc
  change _ ≤ _ ∧ pairAbsence k d P ≤ 3/m^3
  constructor
  · have hsoft := soft_mass_lower hk hd P
    change m/2 * exp (-d/m)-m*(x-2)/3*exp (-2*d*(1-wild P)/x) ≤ _ at hsoft
    have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ m/2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hb (show 0 ≤ m*(x-2)/3 by positivity)
    change 0.498/m ≤ _
    apply le_trans _ hsoft
    have hbig : 0.498/m ≤ m/2*(0.999/m^2)-(m*(x-2)/3)*(2/m^4) := by
      field_simp
      have h' : 0 ≤ m*(m-500) := mul_nonneg hm0.le (by linarith)
      nlinarith only [h',hxm,hm]
    linarith only [hbig,h₁,h₂]
  · have hbound := pair_absence_bound (show 2 ≤ k by omega) hd P
    change pairAbsence k d P ≤ exp (-2*d*(1-wild P)/x)+exp (-d*(1-2*wild P)/m)/x at hbound
    have h' := div_le_div_of_nonneg_right hc hx0.le
    apply hbound.trans
    have h₁ : 2/m^4 ≤ 1/m^3 := by field_simp; linarith
    have h₂ : (2/m^2)/x ≤ 2/m^3 := by field_simp; nlinarith only [hxm,hm]
    calc
      _ ≤ 2/m^4 + (2/m^2)/x := add_le_add hb h'
      _ ≤ 1/m^3+2/m^3 := add_le_add h₁ h₂
      _ = _ := by rw [← add_div]; norm_num

/-- The graph quantity that has to be controlled is expected *incidence*,
not edge density alone. Here eta is the actual glued marked-edge chance
and b the root chance of any incident residual edge. The edge and Palm
identities are made explicit hypotheses for this arithmetic statement. -/
theorem isolated_soft_of_edge_budget (h : SoftWindow ((k:ℝ)-1) d)
    (hs : wild P ≤ 1/((k:ℝ)-1)) {eta b : ℝ}
    (heta : eta ≤ (k:ℝ)/((k:ℝ)-1) * (k:ℝ)^3 * (pairAbsence k d P)^2)
    (hb : b ≤ d*eta) :
    0.49/(k:ℝ) ≤ wild (transform
      (show 2 ≤ k by
        have hh := h.size
        have hh' : (2:ℝ) ≤ k := by linarith
        exact_mod_cast hh') (window_small_d h).1 P) - b := by
  let x : ℝ := k
  let m : ℝ := x-1
  have hxm : x = m+1 := by unfold m; ring
  have hm : 100000000000000 ≤ m := h.size
  have hm0 : 0 < m := by linarith
  have hx0 : 0 < x := by linarith
  have hk : 2 ≤ k := by
    have h : (2:ℝ) ≤ k := by change (2:ℝ) ≤ x; linarith
    exact_mod_cast h
  have hd := window_small_d h
  obtain ⟨hsoft,hpair⟩ := soft_readouts h hs
  have hp : (pairAbsence k d P)^2 ≤ (3/m^3)^2 :=
    pow_le_pow_left₀ (pairAbsence_nonneg hd.1 hk) hpair 2
  have hrat : x/m ≤ 2 := (div_le_iff₀ hm0).mpr (by linarith)
  have hx3 : x^3 ≤ (2*m)^3 := pow_le_pow_left₀ hx0.le (by linarith) 3
  have hmul : x/m*x^3*(pairAbsence k d P)^2 ≤ 2*(2*m)^3*(3/m^3)^2 := by
    gcongr
  have hE : eta ≤ 144/m^3 := by
    refine heta.trans (hmul.trans_eq ?_)
    field_simp
    ring
  have hB : b ≤ 0.000144/m := by
    refine hb.trans ((mul_le_mul_of_nonneg_left hE hd.1).trans ?_)
    have h' := mul_le_mul_of_nonneg_right hd.2 (show 0 ≤ 144/m by positivity)
    rw [show d/m^2*(144/m)=d*(144/m^3) by field_simp,show (0.000001:ℝ)*(144/m)=0.000144/m by ring] at h'
    exact h'
  have hl : (0.49:ℝ)/x ≤ 0.49/m := div_le_div_of_nonneg_left (by norm_num) hm0 (by linarith)
  change 0.49/x ≤ _
  change 0.498/m ≤ _ at hsoft
  have hG : (0.49:ℝ)/m+0.000144/m ≤ 0.498/m := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hm0.le
  linarith only [hl,hG,hsoft,hB]

end Response.ERLower
#print axioms Response.ERLower.soft_readouts
#print axioms Response.ERLower.isolated_soft_of_edge_budget

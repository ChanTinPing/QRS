module

public import CriticalQueryActualLateNativeHoleDensityInterface
public import CriticalQueryActualLateNativeDensityTuning
public import CriticalQueryActualLateNativeProductionPrefix
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive
open scoped Topology
noncomputable section

theorem native_physical_closed_hole_scale (a : ℝ) (ha : a<1) :
    ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n, ∀ P : Finset (Fin n),
    let R := √(n:ℝ)
    let G := terminalSampleHost n z
    let H := residualClosedHole G univ P
    terminalHostDegreeBad n z=false → (P.card:ℝ)≤R^a →
    (n:ℝ)/2≤(H.card:ℝ) ∧ (((univ : Finset (Fin n))\H).card:ℝ)≤4*R^(a+1) := by
  have ev := (native_sqrt_negative_power_tendsto (a-1) (sub_neg.mpr ha)).eventually
    (eventually_le_nhds (show (0:ℝ)<1/8 by norm_num))
  filter_upwards [ev,terminal_host_degree_radius_small (1/32) (by norm_num),
    eventually_ge_atTop (1:ℕ)] with n hPow hκ hn
  intro z P
  dsimp only
  intro hG hP
  let R := √(n:ℝ)
  let G := terminalSampleHost n z
  let H := residualClosedHole G univ P
  let C := (((univ : Finset (Fin n))\H).card:ℝ)
  let Δ := ⌈2*R⌉₊
  have hnN : 0<n := by omega
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hnN
  have hR : 0<R := Real.sqrt_pos.mpr hn0
  have hR2 : R^2=(n:ℝ) := Real.sq_sqrt hn0.le
  have hR1 : 1≤R := by
    have h₁ : (1:ℝ)≤n := by exact_mod_cast hn
    simpa only [R,Real.sqrt_one] using Real.sqrt_le_sqrt h₁
  have hD := (native_tuned_mean_slack n z hnN hG hκ).2
  have hM := (terminal_host_degree_gate_extract hnN z hG (hκ.trans (by norm_num))).2.2.2.1
  have hΔ (v : Fin n) : (neighbors G v).card≤Δ := by
    have hh : ((neighbors G v).card:ℝ)≤(Δ:ℝ) := by
      have hd := (hM v).2
      change degreeReal G v≤2*FixedRawHostWindow.mean G at hd
      exact hd.trans ((show 2*FixedRawHostWindow.mean G≤2*R by linarith only [hD,hR]).trans
        (Nat.le_ceil (2*R)))
    exact_mod_cast hh
  have hΔU : (Δ:ℝ)+1≤4*R := by
    have hh : (Δ:ℝ)<2*R+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hh,hR1]
  have hNat := true_residual_closed_hole_size G P Δ hΔ
  rw [Fintype.card_fin] at hNat
  have hA : (n:ℝ)≤(H.card:ℝ)+(P.card:ℝ)*((Δ:ℝ)+1) := by exact_mod_cast hNat
  have hCeq : C+(H.card:ℝ)=n := by
    have h := card_sdiff_add_card_eq_card (subset_univ H)
    rw [card_univ,Fintype.card_fin] at h
    change (((univ : Finset (Fin n))\H).card:ℝ)+(H.card:ℝ)=n
    exact_mod_cast h
  have hCr : C≤4*R^(a+1) := by
    calc
      C ≤ (P.card:ℝ)*((Δ:ℝ)+1) := by linarith only [hA,hCeq]
      _ ≤ R^a*(4*R) := mul_le_mul hP hΔU (by positivity) (Real.rpow_nonneg hR.le _)
      _ = 4*R^(a+1) := by rw [Real.rpow_add hR,Real.rpow_one]; ring
  have hq : 4*R^(a+1)≤(n:ℝ)/2 := by
    have he : R^(a+1)=R^(a-1)*R^2 := by
      rw [←Real.rpow_natCast,←Real.rpow_add hR]
      congr 1
      push_cast
      ring
    rw [he,hR2]
    have h := mul_le_mul_of_nonneg_right (show R^(a-1)≤1/8 from hPow) hn0.le
    linarith only [h]
  exact ⟨by linarith only [hCeq,hCr,hq],hCr⟩

theorem native_physical_nominal_denominator_slack (a ε : ℝ) (ha : 0≤a) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℝ, ∀ s : ℕ,
    let R := √(n:ℝ)
    0≤D → D≤R → (s:ℝ)≤2*R →
    |(s:ℝ)*D/(n:ℝ)-(s:ℝ)*D/((n:ℝ)-1)|≤ε*R^(a-1) := by
  have ev := (native_sqrt_negative_power_tendsto (-a-1) (by linarith)).eventually
    (eventually_le_nhds (show (0:ℝ)<ε/4 by positivity))
  filter_upwards [ev,eventually_ge_atTop (2:ℕ)] with n hPow hn
  intro D s
  dsimp only
  intro hD hDu hs
  let R := √(n:ℝ)
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hRn : 0<R := Real.sqrt_pos.mpr hn0
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hn1 : 0<(n:ℝ)-1 := by linarith only [hn2]
  have hR2 : R^2=(n:ℝ) := Real.sq_sqrt hn0.le
  have he : (s:ℝ)*D/(n:ℝ)-(s:ℝ)*D/((n:ℝ)-1)=
      -((s:ℝ)*D/((n:ℝ)*((n:ℝ)-1))) := by
    field_simp
    ring
  rw [he,abs_neg,abs_of_nonneg (by positivity)]
  have hN : (s:ℝ)*D≤2*(n:ℝ) := by
    calc
      _ ≤ (2*R)*R := mul_le_mul hs hDu hD (by positivity)
      _ = 2*(n:ℝ) := by rw [←hR2]; ring
  have hTot : (s:ℝ)*D/((n:ℝ)*((n:ℝ)-1))≤4/(n:ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    have hRw : 4/(n:ℝ)*((n:ℝ)*((n:ℝ)-1))=4*((n:ℝ)-1) := by field_simp; ring
    rw [hRw]
    linarith only [hN,hn2]
  apply hTot.trans
  have hId : R^(-a-1)*R^(a-1)=1/(n:ℝ) := by
    rw [←Real.rpow_add hRn]
    have hx : -a-1+(a-1)=-(2:ℝ) := by ring
    rw [hx,Real.rpow_neg hRn.le,Real.rpow_two,hR2,one_div]
  have hp := mul_le_mul_of_nonneg_right
    (show R^(-a-1)≤ε/4 from hPow) (Real.rpow_nonneg hRn.le (a-1))
  rw [hId] at hp
  change 4/(n:ℝ)≤ε*R^(a-1)
  rw [div_eq_mul_inv]
  rw [one_div] at hp
  linarith only [hp]

#print axioms native_physical_closed_hole_scale
#print axioms native_physical_nominal_denominator_slack
end
end JSP960.CriticalQuery.FixedSample

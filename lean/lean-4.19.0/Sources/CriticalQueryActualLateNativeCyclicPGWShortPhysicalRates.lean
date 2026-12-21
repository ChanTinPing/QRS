module

public import CriticalQueryActualLateNativeCyclicPGWShortIntensity
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 5300000 in
theorem native_pgw_short_physical_budget (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : NoTriangle G) (H : Finset V) (R q d μ e : ℝ)
    (hR : 1≤R) (hq : 0≤q) (hqU : q≤4/R) (hd : 0≤d) (hdU : d≤R)
    (hμ : 0≤μ) (hμU : μ≤1) (he : 0≤e)
    (hHost : ∀ k∈({4,5}:Finset ℕ),|2*(k:ℝ)*(forestCoreCatalogLength G k).card-d^k|≤10*e*d^k)
    (hDeg : ∀x,degreeReal G x≤2*R) (hP3 : ∀x y,residualSimpleThreePaths G x y≤2*R) :
    let U := G.comap (Subtype.val : ↥H→V)
    ∀ k∈({4,5}:Finset ℕ),
    |q^k*(forestCoreCatalogLength U k).card-μ^k/(2*(k:ℝ))|≤
      1280*e+1280*|q*d-μ|+12288*((univ\H).card:ℝ)/R^2 := by
  intro U k hk
  let j := ((univ\H).card:ℝ)
  let l₀ := ((forestCoreCatalogLength G k).card:ℝ)
  let l₁ := ((forestCoreCatalogLength U k).card:ℝ)
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hqD : q*d≤4 := by
    have h := mul_le_mul hqU hdU hd (by positivity : 0≤4/R)
    exact h.trans_eq (by field_simp)
  have hK (x : ℕ) : x∈({4,5}:Finset ℕ)→x=4∨x=5 := by intro hx; simpa using hx
  have hk0 : 0<(k:ℝ) := Nat.cast_pos.mpr (by rcases hK k hk with h|h <;> omega)
  obtain ⟨hO0,hO1⟩ := native_pgw_short_hole_omission G hTF H (2*R) (2*R) (by positivity) (by positivity) hDeg hP3 k hk
  have hO : 0≤l₀-l₁ := nonneg_of_mul_nonneg_right hO0 (by positivity)
  have hMul : q^k*(l₀-l₁)≤12288*j/R^2 := by
    have hh : q^k*2*(k:ℝ)*(l₀-l₁)≤(4/R)^k*((k:ℝ)*j*((2*R+2*(2*R))*(2*R)^(k-3))) := by
      have h₁ := mul_le_mul_of_nonneg_left hO1 (pow_nonneg hq k)
      have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hqU k)
        (show 0≤(k:ℝ)*j*((2*R+2*(2*R))*(2*R)^(k-3)) by positivity)
      exact (by
        convert h₁.trans h₂ using 1
        ring)
    apply (le_of_mul_le_mul_right _ (show 0<2*(k:ℝ) by positivity))
    have hc : (4/R)^k*((k:ℝ)*j*((2*R+2*(2*R))*(2*R)^(k-3)))≤
        (12288*j/R^2)*(2*(k:ℝ)) := by
      rcases hK k hk with rfl|rfl
      · norm_num
        have hE : (4/R)^4*(4*j*((2*R+2*(2*R))*(2*R)))=12288*j/R^2 := by
          field_simp
          ring
        rw [hE]
        linarith only [show 0≤12288*j/R^2 by positivity]
      · norm_num
        have hE : (4/R)^5*(5*j*((2*R+2*(2*R))*(2*R)^2))=122880*j/R^2 := by
          field_simp
          ring
        rw [hE]
        ring_nf
        exact le_rfl
    exact (by
      convert hh.trans hc using 1
      ring)
  have hD : |q^k*l₀-(q*d)^k/(2*(k:ℝ))|≤1280*e := by
    have hF : |q^k*l₀-(q*d)^k/(2*(k:ℝ))|=
        q^k*|2*(k:ℝ)*l₀-d^k|/(2*(k:ℝ)) := by
      rw [mul_pow]
      have he : q^k*l₀-q^k*d^k/(2*(k:ℝ))=q^k*(2*(k:ℝ)*l₀-d^k)/(2*(k:ℝ)) := by
        field_simp
        ring
      rw [he,abs_div,abs_mul,abs_of_pos (by positivity : 0<2*(k:ℝ)),abs_of_nonneg (pow_nonneg hq _)]
    rw [hF]
    have h₁ : q^k*|2*(k:ℝ)*l₀-d^k|≤10*e*(q*d)^k := by
      refine (mul_le_mul_of_nonneg_left (hHost k hk) (pow_nonneg hq _)).trans_eq ?_
      rw [mul_pow]
      ring
    have h₂ : (q*d)^k≤1024 := by
      refine (pow_le_pow_left₀ (by positivity) hqD _).trans ?_
      rcases hK k hk with rfl|rfl <;> norm_num
    apply (div_le_iff₀ (by positivity)).mpr
    have h₄ : (4:ℝ)≤k := by rcases hK k hk with rfl|rfl <;> norm_num
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity : 0≤10*e))
    nlinarith only [h₃,mul_le_mul_of_nonneg_left h₄ (show 0≤2560*e by positivity)]
  have hLip : |(q*d)^k/(2*(k:ℝ))-μ^k/(2*(k:ℝ))|≤1280*|q*d-μ| := by
    have hμ4 : μ≤4 := by linarith only [hμU]
    have hk1 : 1≤k := by rcases hK k hk with h|h <;> omega
    have hPow := forest_pow_relative_lipschitz (q*d) μ 4 (by positivity) hμ hqD hμ4 (k-1)
    rw [Nat.sub_add_cancel hk1,Nat.cast_sub hk1,Nat.cast_one,sub_add_cancel] at hPow
    have h'' : (k:ℝ)*4^(k-1)≤1280 := by
      rcases hK k hk with rfl|rfl <;> norm_num
    rw [←sub_div,abs_div,abs_of_pos (by positivity : 0<2*(k:ℝ))]
    apply (div_le_iff₀ (by positivity)).mpr
    have hh : |(q*d)^k-μ^k|≤1280*|q*d-μ| := hPow.trans (by
      convert mul_le_mul_of_nonneg_right h'' (abs_nonneg (q*d-μ)) using 1
      ring)
    refine hh.trans ?_
    have hg : 1≤2*(k:ℝ) := by rcases hK k hk with rfl|rfl <;> norm_num
    simpa only [one_mul,mul_one] using mul_le_mul_of_nonneg_left hg (show 0≤1280*|q*d-μ| by positivity)
  have hΔ : |q^k*l₁-(q*d)^k/(2*(k:ℝ))|≤1280*e+12288*j/R^2 := by
    have heq : q^k*l₁-(q*d)^k/(2*(k:ℝ))=
        (q^k*l₀-(q*d)^k/(2*(k:ℝ)))-q^k*(l₀-l₁) := by ring
    rw [heq]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hq _) hO)]
    exact add_le_add hD hMul
  have hFin := (abs_sub_le (q^k*l₁) ((q*d)^k/(2*(k:ℝ))) (μ^k/(2*(k:ℝ)))).trans (add_le_add hΔ hLip)
  linarith only [hFin]

#print axioms native_pgw_short_physical_budget
end
end JSP960.CriticalQuery.FixedSample

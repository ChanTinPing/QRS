module

public import Response.ERLower.PriceBad
@[expose] public section

/-! Explicit evaluation of both signed Poisson tails. -/
open Finset Real Response.ER
open scoped Classical
noncomputable section
namespace Response.ERLower

theorem exp_quad_small {x : ℝ} (hx : |x|≤1) : exp x≤1+x+x^2 := by
  have h := Real.exp_bound (n:=2) hx (by norm_num)
  norm_num [Finset.sum_range_succ,sq_abs] at h
  have h' := (abs_le.mp h).2
  nlinarith only [h',sq_nonneg x]

theorem two_degree_prices {k : ℕ} {d : ℝ} (hk : 2≤k) (hL : 10000≤log k)
    (hdl : 1.9999*(k:ℝ)*log k≤d) (hdh : d≤2.0001*(k:ℝ)*log k) :
    32*(k:ℝ)*(degreeTailPrice d (floorPrice k) 0.0001 (0.0001*(2.001*(k:ℝ)*log k))+
       degreeTailPrice d (floorPrice k) (-0.0001) (-0.0001*(1.999*(k:ℝ)*log k)))≤
      0.25*exp (-0.8*log k) := by
  let x : ℝ := k
  let L := log x
  let N := x*L
  let z := 4/x
  let r := floorPrice k
  have hK : 10^12≤x := huge_k_real hk hL
  have hx : 0<x := by linarith
  have hL' : 10000≤L := hL
  have hL₀ : 0≤L := by linarith
  have hN : 1000≤N := scale_log_lower hk hL
  have hN₀ : 0≤N := by linarith
  have hdl' : 1.9999*N≤d := by unfold N L x; linarith only [hdl]
  have hdh' : d≤2.0001*N := by unfold N L x; linarith only [hdh]
  have hd : 0≤d := by linarith
  have hr : 0≤r := floorPrice_nn k
  have hz₀ : 0≤z := by unfold z; positivity
  have hz : z≤0.000000001 := (div_le_iff₀ hx).mpr (by linarith)
  have hR (θ : ℝ) : r*exp θ≤exp (θ+z) := by
    rw [exp_add,mul_comm (exp θ)]
    exact mul_le_mul_of_nonneg_right (floor_price_upper hk) (exp_pos θ).le
  have hP : r*exp 0.0001-1≤0.000100012 := by
    have H := exp_quad_small (abs_le.mpr (show -1≤0.0001+z ∧ 0.0001+z≤1 by
      constructor <;> linarith))
    have S := pow_le_pow_left₀ (show 0≤0.0001+z by linarith) (show 0.0001+z≤0.000100001 by linarith) 2
    nlinarith only [hR 0.0001,H,S,hz]
  have hM : r*exp (-0.0001)-1≤ -0.000099989 := by
    have absH : |-0.0001+z|≤0.0001 := abs_le.mpr (by constructor <;> linarith)
    have H := exp_quad_small (show |-0.0001+z|≤1 by linarith)
    have S := pow_le_pow_left₀ (abs_nonneg (-0.0001+z)) absH 2
    rw [sq_abs] at S
    nlinarith only [hR (-0.0001),H,S,hz]
  have tP : d*(r*exp 0.0001-1)-0.0001*(2.001*N)≤ -0.00000006*N := by
    have h := mul_le_mul_of_nonneg_left hP hd
    have h' := mul_le_mul_of_nonneg_right hdh' (by norm_num : (0:ℝ)≤0.000100012)
    linarith only [h,h',hN₀]
  have tM : d*(r*exp (-0.0001)-1)-(-0.0001*(1.999*N))≤ -0.00000006*N := by
    have h := mul_le_mul_of_nonneg_left hM hd
    have h' := mul_le_mul_of_nonpos_right hdl' (by norm_num : (-0.000099989:ℝ)≤0)
    linarith only [h,h',hN₀]
  have hPoly (θ : ℝ) (h : r*exp θ-1≤0.000100012) :
      (d*(r*exp θ))*(d*(r*exp θ)+1)≤10*N^2 := by
    let y := d*(r*exp θ)
    have hy : 0≤y := by unfold y; positivity
    have hyN : y≤3*N := by
      have h' := mul_le_mul hdh' (show r*exp θ≤1.000100012 by linarith)
        (mul_nonneg hr (exp_pos θ).le) (by positivity : 0≤2.0001*N)
      linarith only [h',hN₀]
    have hS := mul_le_mul hyN (show y+1≤3*N+1 by linarith) (show 0≤y+1 by linarith)
      (show 0≤3*N by positivity)
    have hN1 := mul_le_mul_of_nonneg_right (show 3≤N by linarith) hN₀
    nlinarith only [hS,hN1]
  have hPtot : degreeTailPrice d r 0.0001 (0.0001*(2.001*N))≤
        exp (-0.00000006*N)*(10*N^2) :=
    mul_le_mul (exp_le_exp.mpr tP) (hPoly 0.0001 hP) (by positivity) (exp_pos _).le
  have hMtot : degreeTailPrice d r (-0.0001) (-0.0001*(1.999*N))≤
        exp (-0.00000006*N)*(10*N^2) :=
    mul_le_mul (exp_le_exp.mpr tM) (hPoly (-0.0001) (by linarith)) (by positivity) (exp_pos _).le
  have hAdd := mul_le_mul_of_nonneg_left (add_le_add hPtot hMtot) (show 0≤32*x by positivity)
  rw [mul_assoc (2.001:ℝ) (k:ℝ) (log k),mul_assoc (1.999:ℝ) (k:ℝ) (log k)]
  change 32*x*(degreeTailPrice d r 0.0001 (0.0001*(2.001*N))+
    degreeTailPrice d r (-0.0001) (-0.0001*(1.999*N)))≤0.25*exp (-0.8*L)
  refine hAdd.trans ?_
  have hE : x=exp L := (exp_log hx).symm
  have hLX : L≤x := by rw [hE]; linarith [add_one_le_exp L]
  have hXpol : 640*x*N^2≤exp (6*L) := by
    rw [show 6*L=(6:ℕ)*L by push_cast; ring,exp_natCast_mul,← hE]
    have hN' : N≤x^2 := by unfold N; nlinarith only [mul_le_mul_of_nonneg_left hLX hx.le]
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN₀ hN' 2) (show 0≤640*x by positivity)
    have h₁ := mul_le_mul_of_nonneg_right (show 640≤x by linarith) (show 0≤x^5 by positivity)
    nlinarith only [hp,h₁]
  have hNexp : exp (-0.00000006*N)*exp (6*L)≤exp (-2*L) := by
    rw [← exp_add]
    have hh := mul_le_mul_of_nonneg_right (show 8≤0.00000006*x by linarith) hL₀
    unfold N
    exact exp_le_exp.mpr (by linarith only [hh])
  have H := mul_le_mul_of_nonneg_left hXpol (exp_pos (-0.00000006*N)).le
  have hG : exp (-2*L)≤0.25*exp (-0.8*L) := by
    have hh : 4≤exp (1.2*L) := by linarith [add_one_le_exp (1.2*L)]
    have hz := mul_le_mul_of_nonneg_left hh (exp_pos (-2*L)).le
    rw [← exp_add,show -2*L+1.2*L = -0.8*L by ring] at hz
    linarith only [hz]
  nlinarith only [H,hNexp,hG]

end Response.ERLower

#print axioms Response.ERLower.two_degree_prices

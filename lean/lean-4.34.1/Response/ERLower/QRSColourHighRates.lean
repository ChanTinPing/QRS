module

public import Response.ERLower.QRSColourHighContract
@[expose] public section

/-! A common numerical bound for the already-normalized regular and
Poisson contractions. The constants are intentionally unoptimized. -/
open scoped Classical BigOperators
open Real Finset Response.ER Response.ER.Channel Response.ER.Probe
noncomputable section
namespace Response.ERLower.QRSColour

def highR (k : ℕ) : ℝ := 1-(197/100:ℝ)/k

private theorem highR_data {k : ℕ} (hk : 256≤k) :
    0≤highR k ∧ (1/2:ℝ)≤starR k ∧ starR k≤1 ∧
    highR k/starR k-1≤-(97/100:ℝ)/k := by
  have h : (256:ℝ)≤k := by exact_mod_cast hk
  have hp : 0<(k:ℝ) := by linarith
  have hh : (1/2:ℝ)≤starR k := by
    unfold starR
    have h1 := (div_le_iff₀ hp).mpr (show (1:ℝ)≤(1/2:ℝ)*k by linarith)
    linarith
  have h1 : starR k≤1 := sub_le_self _ (div_nonneg (by norm_num) hp.le)
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith)),hh,h1,?_⟩
  have hs : 0<starR k := by linarith
  rw [show highR k/starR k-1=(highR k-starR k)/starR k by field_simp]
  rw [show highR k-starR k=-(97/100:ℝ)/k by unfold highR starR; ring]
  apply (div_le_iff₀ hs).mpr
  have hn : -(97/100:ℝ)/k≤0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le
  simpa using mul_le_mul_of_nonpos_left h1 hn

private theorem high_exponential_common {k : ℕ} (hk : 256≤k) (hL : 100≤log (k:ℝ))
    {t : ℝ} (ht : 0≤t) (ht' : t≤3*(k:ℝ)*log (k:ℝ)) :
    (k:ℝ)*t*exp (-(7/2:ℝ)*log (k:ℝ))+
      (t/starR k)*exp (-(9/5:ℝ)*log (k:ℝ)) < 1 := by
  let L := log (k:ℝ)
  have hL0 : 0≤L := by linarith
  have hK : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hR := (highR_data hk).2.1
  have hRs : 0<starR k := by linarith
  have hE : exp L=k := exp_log hK
  have h1 : (k:ℝ)^2*exp (-(7/2:ℝ)*L)=exp (-(3/2:ℝ)*L) := by
    rw [← hE,←exp_natCast_mul,←exp_add]
    congr 1
    ring
  have h2 : (k:ℝ)*exp (-(9/5:ℝ)*L)=exp (-(4/5:ℝ)*L) := by
    rw [← hE,←exp_add]
    congr 1
    ring
  have hh1 : (k:ℝ)*t*exp (-(7/2:ℝ)*L)≤3*L*exp (-(3/2:ℝ)*L) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' hK.le) (exp_pos _).le).trans_eq ?_
    rw [←h1]
    ring
  have hh2 : t/starR k*exp (-(9/5:ℝ)*L)≤6*L*exp (-(4/5:ℝ)*L) := by
    have hT : t/starR k≤2*t := (div_le_iff₀ hRs).mpr (by
      nlinarith only [mul_nonneg ht (sub_nonneg.mpr hR)])
    have h := hT.trans (show 2*t≤6*(k:ℝ)*L by linarith)
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
    rw [←h2]
    ring
  have hsmall : 9*L*exp (-(4/5:ℝ)*L)<1 := by
    have h₃ : (2/5:ℝ)*L≤exp ((2/5:ℝ)*L) := by linarith [add_one_le_exp ((2/5:ℝ)*L)]
    have h₄ : 45/2 < exp ((2/5:ℝ)*L) := by linarith [add_one_le_exp ((2/5:ℝ)*L)]
    rw [show -(4/5:ℝ)*L= -((2/5:ℝ)*L) + -((2/5:ℝ)*L) by ring,exp_add,exp_neg]
    have he : (9:ℝ)*L*(exp ((2/5:ℝ)*L))⁻¹≤45/2 := by
      rw [←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      linarith
    calc
      _ = (9*L*(exp ((2/5:ℝ)*L))⁻¹)*(exp ((2/5:ℝ)*L))⁻¹ := by ring
      _ ≤ (45/2:ℝ)*(exp ((2/5:ℝ)*L))⁻¹ :=
        mul_le_mul_of_nonneg_right he (inv_nonneg.mpr (exp_pos _).le)
      _ < 1 := by
        rw [←div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
        simpa using h₄
  have hexp : exp (-(3/2:ℝ)*L)≤exp (-(4/5:ℝ)*L) := exp_le_exp.mpr (by linarith)
  exact (add_le_add (hh1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))) hh2).trans_lt
    (by convert hsmall using 1; ring)

theorem highPoissonFactor_lt_one {k : ℕ} (hk : 256≤k) (hL : 100≤log (k:ℝ))
    {d : ℝ} (hd : 0≤d)
    (hdlo : (19/10:ℝ)*(k:ℝ)*log (k:ℝ)≤d) (hdhi : d≤3*(k:ℝ)*log (k:ℝ)) :
    highPoissonFactor k d (highR k)<1 := by
  have hK : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hL0 : 0≤log (k:ℝ) := by linarith
  have h₁ : d*(highR k-1)≤-(7/2:ℝ)*log (k:ℝ) := by
    rw [show highR k-1=-(197/100:ℝ)/k by unfold highR; ring]
    have h := mul_le_mul_of_nonpos_right hdlo (show -(197/100:ℝ)/k≤0 by
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hK.le)
    have he : (19/10:ℝ)*k*log (k:ℝ)*(-(197/100:ℝ)/k) =
        -(19/10:ℝ)*(197/100:ℝ)*log (k:ℝ) := by field_simp
    rw [he] at h
    linarith
  have h₂ : d*(highR k/starR k-1)≤-(9/5:ℝ)*log (k:ℝ) := by
    have h := mul_le_mul_of_nonneg_left (highR_data hk).2.2.2 hd
    have hh := mul_le_mul_of_nonpos_right hdlo (show -(97/100:ℝ)/k≤0 by
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hK.le)
    have he : (19/10:ℝ)*k*log (k:ℝ)*(-(97/100:ℝ)/k) =
        -(19/10:ℝ)*(97/100:ℝ)*log (k:ℝ) := by field_simp
    rw [he] at hh
    linarith
  unfold highPoissonFactor
  exact (add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₁) (mul_nonneg hK.le hd))
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₂) (div_nonneg hd (starR_pos (by omega)).le))).trans_lt
    (high_exponential_common hk hL hd hdhi)

theorem highDegreeFactor_lt_one {k n : ℕ} (hk : 256≤k) (hL : 100≤log (k:ℝ))
    (hdlo : (19/10:ℝ)*(k:ℝ)*log (k:ℝ)≤n) (hdhi : (n:ℝ)+1≤3*(k:ℝ)*log (k:ℝ)) :
    highDegreeFactor k n (highR k)<1 := by
  have hK : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hL0 : 0≤log (k:ℝ) := by linarith
  have hR := (starR_pos (k:=k) (by omega)).le
  obtain ⟨hr,hr0,hr1,hrr⟩ := highR_data hk
  have hrp : 0<starR k := by linarith
  have h₁ : (n:ℝ)*(highR k-1)≤-(7/2:ℝ)*log (k:ℝ) := by
    rw [show highR k-1=-(197/100:ℝ)/k by unfold highR; ring]
    have h := mul_le_mul_of_nonpos_right hdlo (show -(197/100:ℝ)/k≤0 by
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hK.le)
    have he : (19/10:ℝ)*k*log (k:ℝ)*(-(197/100:ℝ)/k) =
        -(19/10:ℝ)*(197/100:ℝ)*log (k:ℝ) := by field_simp
    rw [he] at h
    linarith
  have h₂ : (n:ℝ)*(highR k/starR k-1)≤-(9/5:ℝ)*log (k:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hrr (Nat.cast_nonneg n)
    have hh := mul_le_mul_of_nonpos_right hdlo (show -(97/100:ℝ)/k≤0 by
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hK.le)
    have he : (19/10:ℝ)*k*log (k:ℝ)*(-(97/100:ℝ)/k) =
        -(19/10:ℝ)*(97/100:ℝ)*log (k:ℝ) := by field_simp
    rw [he] at hh
    linarith
  have e (x : ℝ) (hx : 0≤x) : x^n≤exp ((n:ℝ)*(x-1)) := by
    rw [exp_natCast_mul]
    exact pow_le_pow_left₀ hx (by linarith [add_one_le_exp (x-1)]) _
  have hsplit : highDegreeFactor k n (highR k) =
      k*((n:ℝ)+1)*(highR k)^n+(((n:ℝ)+1)/starR k)*(highR k/starR k)^n := by
    unfold highDegreeFactor
    rw [pow_succ,div_pow]
    have hN : (starR k)^n≠0 := pow_ne_zero _ hrp.ne'
    field_simp
  rw [hsplit]
  have h := add_le_add
    (mul_le_mul_of_nonneg_left ((e _ hr).trans (exp_le_exp.mpr h₁)) (by positivity : 0≤(k:ℝ)*(n+1)))
    (mul_le_mul_of_nonneg_left ((e _ (div_nonneg hr hR)).trans (exp_le_exp.mpr h₂))
      (by positivity : 0≤((n:ℝ)+1)/starR k))
  exact h.trans_lt (high_exponential_common hk hL (by positivity) hdhi)

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.highPoissonFactor_lt_one
#print axioms Response.ERLower.QRSColour.highDegreeFactor_lt_one
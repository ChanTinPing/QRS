module

public import Response.ERLower.GoodSector
public import Response.ERLower.PriorCaps
@[expose] public section

/-! The bare validity floor and the prior norm in the actual degree
window. These do not rely on approximate colour symmetry. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {k : ℕ}

theorem A_floor (ps : List (Letter k)) (a : Fin k) {c : ℝ} (hc : 0≤c)
    (h : ∀ p ∈ ps,c≤1-p.p a) :
    c^ps.length ≤ Channel.A ps a := by
  induction ps with
  | nil => simp [Channel.A,E]
  | cons p ps ih =>
    rw [List.length_cons,pow_succ,hit_append]
    rw [mul_comm (c^ps.length)]
    exact mul_le_mul (h p (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
      (pow_nonneg hc _) (sub_nonneg.mpr (p.le a))

theorem A_le_validity (ps : List (Letter k)) (a : Fin k) :
    Channel.A ps a ≤ Channel.Z ps := by
  apply Channel.mono
  intro s
  by_cases h : a∈s
  · have h' : s.card ≠ 0 := (Finset.card_pos.mpr ⟨a,h⟩).ne'
    simp [h,h',live]
  · change (if a ∈ s then (1:ℝ) else 0)≤live s
    simp only [h,ite_false,live]
    split <;> norm_num

theorem validity_floor (ps : List (Letter k)) (hk : 2≤k)
    (hq : ∀ p ∈ ps,∀ a,p.p a≤1/(k:ℝ)) :
    (1-1/(k:ℝ))^ps.length ≤ Channel.Z ps := by
  have hK : (2:ℝ)≤k := by exact_mod_cast hk
  have hc : 0 ≤ 1-1/(k:ℝ) := sub_nonneg.mpr ((div_le_iff₀ (by positivity : (0:ℝ)<k)).mpr (by linarith))
  let a : Fin k := ⟨0, by omega⟩
  exact (A_floor ps a hc (fun p hp => sub_le_sub_left (hq p hp a) _)).trans (A_le_validity ps a)

theorem typical_prior_valid (ps : List (Letter k)) (hk : 2≤k) (hL : 10000≤log k)
    (hn : (ps.length:ℝ) ≤ 2.001*(k:ℝ)*log k)
    (hq : ∀ p ∈ ps,∀ a,p.p a≤1/(k:ℝ)) :
    exp (-1.01*log k) ≤ Channel.Z ps := by
  let x : ℝ := k
  let L := log x
  let α := 1-1/x
  have hx : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hx' : 0<x := hx
  have hL' : 10000≤L := hL
  have hLp : 0<L := by linarith
  have hlarge : 1+L ≤ x := by simpa [L,exp_log hx',add_comm] using add_one_le_exp L
  have hX : 1001≤x := by linarith
  have hα : 0<α := by unfold α; exact sub_pos.mpr ((div_lt_iff₀ hx').mpr (by linarith))
  have hlog : -1.001/x ≤ log α := by
    have h := one_sub_inv_le_log_of_pos hα
    have e : 1-1/α = -(1/(x-1)) := by
      have hX' : x-1≠0 := by linarith
      unfold α
      field_simp
      ring
    rw [← one_div,e] at h
    refine le_trans ?_ h
    have hh : 1/(x-1) ≤ 1.001/x := by
      rw [div_le_div_iff₀ (by linarith : 0<x-1) hx']
      linarith
    simpa only [neg_div] using neg_le_neg hh
  have hneg : -1.001/x≤0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hx'.le
  have hmul : -2.004*L ≤ (ps.length:ℝ)*log α := by
    have h₁ := mul_le_mul_of_nonneg_left hlog (show (0:ℝ)≤ps.length by positivity)
    have h₂ := mul_le_mul_of_nonpos_right hn hneg
    have e : 2.001*x*L*(-1.001/x) = -(2.001*1.001)*L := by field_simp
    change 2.001*x*L*(-1.001/x) ≤ (ps.length:ℝ)*(-1.001/x) at h₂
    rw [e] at h₂
    linarith only [h₁,h₂,hLp]
  have hA (a : Fin k) : exp (-2.004*L) ≤ Channel.A ps a := by
    have h := exp_le_exp.mpr hmul
    rw [exp_natCast_mul,exp_log hα] at h
    exact h.trans (A_floor ps a hα.le (fun p hp => sub_le_sub_left (hq p hp a) _))
  have hS := sum_le_sum (s:=univ) (fun a _ => hA a)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hS
  have e : x*exp (-2.004*L)=exp (-1.004*L) := by
    rw [← exp_log hx',← exp_add]
    congr 1
    change L + -2.004*L = _
    ring
  change x*exp (-2.004*L) ≤ missingSum ps at hS
  rw [e] at hS
  have hms : 0≤missingSum ps := sum_nonneg (fun a _ => hit_nn ps a)
  have he : exp (-1.004*L)≤1 := exp_le_one_iff.mpr (by linarith)
  have h₂ : 2 ≤ exp (0.006*L) := by linarith [add_one_le_exp (0.006*L)]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (exp_pos (-1.01*L)).le
  rw [← exp_add,show -1.01*L+0.006*L = -1.004*L by ring] at h₃
  calc
    exp (-1.01*L) ≤ exp (-1.004*L)/(1+exp (-1.004*L)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [h₃,mul_le_mul_of_nonneg_left he (exp_pos (-1.01*L)).le]
    _ ≤ missingSum ps/(1+missingSum ps) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith : 0<1+missingSum ps)]
      nlinarith only [hS]
    _ ≤ _ := Z_missing_lower ps

theorem typical_prior_norm (ps : List (Letter k)) (hk : 2≤k) (hL : 10000≤log k)
    (hn : (ps.length:ℝ) ≤ 2.001*(k:ℝ)*log k)
    (hq : ∀ p ∈ ps,∀ a,p.p a≤1/(k:ℝ))
    (hs : ∀ a,1.998*log k ≤ (ps.map (fun p => p.p a)).sum) :
    (∑ a,(normalizedLetter ps a)^2) ≤ exp (-0.98*log k) := by
  let L : ℝ := log k
  have hL' : 0<L := by linarith
  have hx : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hA (a : Fin k) : Channel.A ps a≤exp (-1.998*L) :=
    (A_exp_bound ps a).trans (exp_le_exp.mpr (by linarith [hs a]))
  have hnrm : max (exp (-1.998*L)) (((k:ℝ)*exp (-1.998*L))^2/2) ≤ exp (-1.996*L) := by
    apply max_le
    · exact exp_le_exp.mpr (by linarith)
    · have e : (k:ℝ)*exp (-1.998*L)=exp (-0.998*L) := by
        rw [← exp_log hx,← exp_add]; congr 1
        change L + -1.998*L = _
        ring
      rw [e,← exp_natCast_mul]
      norm_num
      convert (div_le_self (exp_pos (-1.996*L)).le (by norm_num : (1:ℝ)≤2)) using 1 <;> ring
  have h := prior_norm_bound ps hA (exp_pos _).le hnrm (exp_pos _) (typical_prior_valid ps hk hL hn hq)
  refine h.trans ?_
  rw [← exp_sub]
  exact exp_le_exp.mpr (by change -1.996*L-(-1.01*L)≤ -0.98*L; linarith)

end Response.ERLower

#print axioms Response.ERLower.validity_floor
#print axioms Response.ERLower.typical_prior_norm

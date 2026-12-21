module

public import Response.ERLower.LowNumbers
public import Response.ERLower.LowValidity
@[expose] public section

/-! Explicit fixed-degree posterior validity tail for the low-information
region. The stated logarithmic cutoff is deliberately loose. -/
open Real Finset Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {X : Type} [Fintype X] {k n : ℕ}

theorem low_validity_numeric (μ : Probe.Law X) (Q W : X → Letter k)
    (hk : 2 ≤ k) (hL : 10000 ≤ log k) (hn0 : 0 < n)
    (hn : (n:ℝ) ≤ 2.001*(k:ℝ)*log k)
    (hp : ∀ a,avg μ (fun x => (Q x).p a) ≤ 1/(k:ℝ))
    (hσ : ∀ a,avg μ (fun x => ((Q x).p a)^2) ≤ 0.0001/(k:ℝ))
    (hW : ∀ x a,(W x).p a ≤ 1/(k:ℝ)) :
    probOf (iid μ (Fin n)) (fun p => Channel.Z (List.ofFn (Q ∘ p)) < exp (-1.05*log k)) ≤
      (n:ℝ)*(k:ℝ)^4*avg μ (fun x => normChange (Q x) (W x)) *
        exp (-exp (0.9*log k)) := by
  let x : ℝ := k
  let L : ℝ := log x
  let T := 2.02*L
  let b := exp (0.99*L)
  let R := 0.002*exp (0.998*L)
  let u : ℝ := 1/x^2
  let e : ℝ := 1/x+u
  have hx : 0 < x := by change (0:ℝ) < (k:ℝ); exact_mod_cast (show 0 < k by omega)
  have hL' : 10000 ≤ L := hL
  have hLp : 0 < L := by linarith
  have hxL : 1+L ≤ x := by simpa [L,exp_log hx, add_comm] using add_one_le_exp L
  have hxB : 1000 ≤ x := by linarith
  have hN : (n:ℝ) ≤ 2.001*x*L := hn
  have hB : b ≤ x := by
    rw [← exp_log hx]
    exact exp_le_exp.mpr (by change 0.99*L ≤ L; linarith)
  have hu : 0 < u := by unfold u; positivity
  have he : 0 ≤ e := by unfold e; positivity
  have he1 : e ≤ 1.001/x := by
    unfold e u
    field_simp
    nlinarith only [hxB,hx]
  have he2 : e ≤ 1/2 := he1.trans ((div_le_iff₀ hx).mpr (by linarith))
  have he3 : e+e^2 ≤ 1.003/x := by
    have h := add_le_add he1 (pow_le_pow_left₀ he he1 2)
    refine h.trans ?_
    field_simp
    nlinarith only [hxB,hx]
  have hbudget : (n:ℝ)*(e+e^2) ≤ T := by
    have h := mul_le_mul hN he3 (by positivity) (by positivity : 0≤2.001*x*L)
    have he : 2.001*x*L*(1.003/x) = 2.001*1.003*L := by field_simp
    rw [he] at h
    unfold T
    linarith only [h,hLp]
  have hmean : b+6+R ≤ avg (iid μ (Fin n)) (fun p => readScore T (Q ∘ p)) := by
    refine le_trans ?_ (low_total_mean μ Q hk hLp hn hp hσ)
    have h : 3500 ≤ exp (0.008*L) := by
      have h' : 21 ≤ exp (0.002*L) := by linarith [add_one_le_exp (0.002*L)]
      have h'' := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤21) h' 4
      rw [← exp_natCast_mul] at h''
      calc
        (3500:ℝ) ≤ 194481 := by norm_num
        _ ≤ _ := by convert h'' using 1 <;> ring
    have hbre : 1 ≤ b := by
      unfold b
      exact one_le_exp_iff.mpr (by positivity)
    have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ b by positivity)
    have he : exp (0.008*L)*b=exp (0.998*L) := by unfold b; rw [← exp_add]; congr 1; ring
    rw [he] at h'
    unfold R
    linarith only [hbre,h']
  have ht := low_validity_tail μ Q W
    (show 0 ≤ b by positivity) hB (show 0≤R by unfold R; positivity) he he2 hn0 hu hmean hbudget
    (fun t a => by exact add_le_add (hW t a) le_rfl)
  have threshold : exp (-1.05*L) ≤ b*exp (-T-1)/(1+b*exp (-T-1)) := by
    have hprod : b*exp (-T-1) = exp (-1.03*L-1) := by
      unfold b T
      rw [← exp_add]
      congr 1
      ring
    rw [hprod]
    have hf : exp (-1.03*L-1) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have h₂ : 2 ≤ exp (0.02*L-1) := by linarith [add_one_le_exp (0.02*L-1)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (exp_pos (-1.05*L)).le
    rw [← exp_add,show -1.05*L+(0.02*L-1) = -1.03*L-1 by ring] at h₃
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [h₃,mul_le_mul_of_nonneg_left hf (exp_pos (-1.05*L)).le]
  have expBudget : exp (0.9*L) ≤ (2*R^2)/((n:ℝ)*6^2) := by
    have hA : 100000000*L ≤ exp (0.096*L) := by
      have hM : 100 ≤ exp (0.016*L) := by linarith [add_one_le_exp (0.016*L)]
      have hML : 0.01*L ≤ exp (0.016*L) := by linarith [add_one_le_exp (0.016*L)]
      have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤100) hM 5
      have hprod := mul_le_mul hpow hML (show 0≤0.01*L by positivity) (show 0≤exp (0.016*L)^5 by positivity)
      rw [← pow_succ,← exp_natCast_mul] at hprod
      norm_num at hprod ⊢
      convert hprod using 1 <;> ring
    have hEL : x*exp (0.9*L)*exp (0.096*L) = (exp (0.998*L))^2 := by
      rw [← exp_log hx,← exp_add,← exp_add,← exp_natCast_mul]
      congr 1
      push_cast
      change L+0.9*L+0.096*L = _
      ring
    have h0 : 0 < (n:ℝ)*6^2 := mul_pos (by exact_mod_cast hn0) (by norm_num)
    rw [le_div_iff₀ h0]
    have hN' := mul_le_mul_of_nonneg_left hN ((exp_pos (0.9*L)).le)
    have hA' := mul_le_mul_of_nonneg_left hA (show 0≤x*exp (0.9*L) by positivity)
    rw [hEL] at hA'
    unfold R
    nlinarith only [hN',hA',mul_nonneg hx.le (mul_nonneg hLp.le (exp_pos (0.9*L)).le)]
  have hcmp : probOf (iid μ (Fin n)) (fun p => Channel.Z (List.ofFn (Q ∘ p)) < exp (-1.05*L)) ≤
      probOf (iid μ (Fin n)) (fun p => Channel.Z (List.ofFn (Q ∘ p)) <
          b*exp (-T-1)/(1+b*exp (-T-1))) := by
    unfold probOf
    apply Probe.mono
    intro a
    split
    · rename_i ha
      simp [ha.trans_le threshold]
    · split <;> norm_num
  apply (hcmp.trans ht).trans
  have hh : (n:ℝ)*(avg μ (fun y => normChange (Q y) (W y))/u^2) =
      (n:ℝ)*x^4*avg μ (fun y => normChange (Q y) (W y)) := by
    unfold u
    field_simp
  rw [hh]
  apply mul_le_mul_of_nonneg_left _ (by
    have h : 0 ≤ avg μ (fun y => normChange (Q y) (W y)) :=
      Probe.nonneg _ (fun y => sum_nonneg (fun _ _ => sq_nonneg _))
    positivity)
  refine exp_le_exp.mpr ?_
  change -(2*R^2)/((n:ℝ)*6^2) ≤ -exp (0.9*L)
  rw [neg_div]
  exact neg_le_neg expBudget

end Response.ERLower

#print axioms Response.ERLower.low_validity_numeric

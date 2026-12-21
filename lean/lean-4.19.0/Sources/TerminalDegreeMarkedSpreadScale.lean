module

public import TerminalDegreeMarkedPathDeficit
public import Mathlib.Tactic
@[expose] public section

/-! Convert rooted birth deficits to the normalized marked path count.
Every ratio compares the full shape to an **induced rooted quotient**,
not to the unrooted shape. The whole long suffix compares to itself. -/
namespace JSP960.TerminalDegreeAdaptive
noncomputable section

def degreeRootScale (n p : ℝ) (a e : ℕ) : ℝ := n^a*p^e

theorem degree_root_scale_deficit
    {n p D : ℝ} (hn : 0<n) (hp : 0<p) (hp1 : p≤1) (hD : D=n*p^2)
    {a e k : ℕ} (hE : e≤2*a+k) :
    p^k*D^a≤degreeRootScale n p a e := by
  unfold degreeRootScale
  calc
    _=n^a*p^(2*a+k) := by rw [hD,pow_add,pow_mul,mul_pow]; ring
    _≤_ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hp1 hE) (pow_nonneg hn.le _)

theorem degree_fixed_tip_root_scale
    {n p D : ℝ} (hn : 0<n) (hp : 0<p) (hD : D=n*p^2)
    {a e ell δ : ℕ} (ha : 1≤a+ell) (he : δ≤e+2*ell) :
    degreeRootScale n p (a+ell-1) (e+2*ell-δ)=
      degreeRootScale n p a e*D^ell/(n*p^δ) := by
  unfold degreeRootScale
  have hN : n*p^δ≠0 := mul_ne_zero hn.ne' (pow_ne_zero _ hp.ne')
  apply (eq_div_iff hN).mpr
  rw [hD,mul_pow,←pow_mul]
  calc
    _=(n^(a+ell-1)*n)*(p^(e+2*ell-δ)*p^δ) := by ring
    _=n^(a+ell)*p^(e+2*ell) := by
      rw [←pow_succ,←pow_add]
      congr 2 <;> omega
    _=_ := by rw [pow_add n a ell,pow_add p e (2*ell)]; ring

theorem degree_short_marked_quotient_bound
    {n p D N F S : ℝ} (hn : 0<n) (hp : 0<p) (hN : 0<N) (hK : 1≤D) {δ ell : ℕ} (hδ : δ≤1)
    (hLower : p^(1-δ)≤S) (hF : F=N*D^ell/(n*p^δ)) :
    (F/S)/N≤D^ell/(n*p) := by
  have hz : 0<p^(1-δ) := pow_pos hp _
  have hS:=hz.trans_le hLower
  have hH : p^δ*p^(1-δ)=p := by
    rw [←pow_add,show δ+(1-δ)=1 by omega,pow_one]
  rw [hF]
  calc
    _≤((N*D^ell/(n*p^δ))/p^(1-δ))/N :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) hz hLower) hN.le
    _=_ := by
      have he : (n*p^δ)*(p^(1-δ)*N)=n*p*N := by
        calc
          _=n*(p^δ*p^(1-δ))*N := by ring
          _=_ := by rw [hH]
      rw [div_div,div_div,he]
      field_simp
      ring

theorem degree_long_marked_quotient_bound
    {n p D S : ℝ} (hn : 0<n) (hp : 0<p)
    {L δ : ℕ} (hδ : δ≤1)
    (hS : S=D^L/(n*p^δ) ∨ p^(1-δ)≤S)
    (hSmall : D^L≤n*p) :
    (D^L/(n*p^δ))/S≤1 := by
  have hH : p^δ*p^(1-δ)=p := by
    rw [←pow_add,show δ+(1-δ)=1 by omega,pow_one]
  rcases hS with hEq|hLo
  · rw [hEq]
    exact div_self_le_one _
  · have hSpos : 0<S := (pow_pos hp _).trans_le hLo
    apply (div_le_one hSpos).mpr
    refine le_trans ?_ hLo
    apply (div_le_iff₀ (mul_pos hn (pow_pos hp _))).mpr
    rw [mul_comm (p^(1-δ)),mul_assoc,hH]
    exact hSmall

#print axioms degree_fixed_tip_root_scale
#print axioms degree_short_marked_quotient_bound
#print axioms degree_long_marked_quotient_bound
end
end JSP960.TerminalDegreeAdaptive

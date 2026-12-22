module

public import SATDotBitPower
public import SATDotNumericAxis
@[expose] public section

/-! Signed lower enclosures of a polynomial on a SAT report cell.
Positive coefficients take a tangent at the old-coordinate midpoint;
negative coefficients take the endpoint chord. -/
noncomputable section
namespace Response.SATSign.DotMoment.NumericAxis
open Finset

def numericBentPower (c m z : ℝ) (n : ℕ) :=
  if 0 ≤ c then c*(m^n+(n:ℝ)*m^(n-1)*(z-m)) else c*z^n

theorem numericBentPower_lower_chord {c m x x₀ x₁ a b : ℝ}
    (hm : 0 ≤ m) (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) (hx : x=a*x₀+b*x₁) (n : ℕ) :
    a*numericBentPower c m x₀ n+b*numericBentPower c m x₁ n ≤ c*x^n := by
  unfold numericBentPower
  split_ifs with hc
  · have hx' : 0 ≤ x := by rw [hx]; positivity
    have hm' := mul_le_mul_of_nonneg_left (pow_lower_tangent hx' hm n) hc
    refine le_trans ?_ hm'
    have he : a*(c*(m^n+(n:ℝ)*m^(n-1)*(x₀-m)))+
        b*(c*(m^n+(n:ℝ)*m^(n-1)*(x₁-m))) = c*(m^n+(n:ℝ)*m^(n-1)*(x-m)) := by
      rw [hx]
      linear_combination (c*(m^n-(n:ℝ)*m^(n-1)*m))*h
    exact he.le
  · have hm' := mul_le_mul_of_nonpos_left
      (pow_upper_chord hx₀ hx₁ ha hb h hx n) (le_of_not_ge hc)
    linear_combination hm'

def scaleBox (S a b : ℤ) : Box := (⟨a*S,a*S⟩ : Box).dotDivPos b

theorem scaleBox_sound {S a b : ℤ} (hb : 0<b) :
    (scaleBox S a b).Holds S ((a:ℝ)/(b:ℝ)) := by
  apply Box.holds_dotDivPos hb
  simp [Box.Holds, mul_comm]

def polyLower (S C x z : ℤ) (n : ℕ) (v : ℤ) : ℤ :=
  if n=0 then v*S
  else if 0≤v then
    let c := v*(z+(n:ℤ)*(2*x-z))
    let B := powerBox S (scaleBox S z (2*C)) (n-1)
    c*(if 0≤c then B.lo else B.hi)/(2*C)
  else v*(powerBox S (scaleBox S x C) n).hi

theorem polyLower_sound {S C x z : ℤ} (hS : 0<S) (hC : 0<C) (n : ℕ) (v : ℤ) :
    (polyLower S C x z n v:ℝ)/((S:ℝ)*10^12) ≤
      numericBentPower ((v:ℝ)/10^12) ((z:ℝ)/(2*(C:ℝ))) ((x:ℝ)/(C:ℝ)) n := by
  have S0 : 0<(S:ℝ) := by exact_mod_cast hS
  have C0 : 0<(C:ℝ) := by exact_mod_cast hC
  have h₂ : 0<2*C := by positivity
  have SV : 0<(S:ℝ)*10^12 := by positivity
  have vSign : (0:ℝ)≤(v:ℝ)/10^12 ↔ 0≤v := by
    constructor
    · intro h
      have ht := (le_div_iff₀ (by norm_num : (0:ℝ)<10^12)).mp h
      exact_mod_cast (show (0:ℝ)≤(v:ℝ) by linarith only [ht])
    · exact fun h => div_nonneg (by exact_mod_cast h) (by norm_num)
  apply (div_le_iff₀ SV).2
  by_cases hn : n=0
  · subst n
    norm_num [polyLower,numericBentPower]
    linarith
  by_cases hv : 0≤v
  · simp only [polyLower,hn,ite_false,ite_eq_left hv,numericBentPower,vSign]
    let c : ℤ := v*(z+(n:ℤ)*(2*x-z))
    let B := powerBox S (scaleBox S z (2*C)) (n-1)
    let k := if 0≤c then B.lo else B.hi
    let m : ℝ := (z:ℝ)/(2*(C:ℝ))
    let p : ℝ := (x:ℝ)/(C:ℝ)
    have hB : B.Holds S (m^(n-1)) := by
      simpa only [B,m,Int.cast_mul,Int.cast_ofNat] using
        powerBox_sound hS (scaleBox_sound (a:=z) h₂) (n-1)
    have hb : (c:ℝ)*(k:ℝ) ≤ (c:ℝ)*((S:ℝ)*m^(n-1)) := by
      by_cases h : 0≤c
      · have h' : (0:ℝ)≤(c:ℝ) := by exact_mod_cast h
        simpa only [k,ite_eq_left h] using mul_le_mul_of_nonneg_left hB.1 h'
      · have h' : (c:ℝ)≤0 := by exact_mod_cast (le_of_lt (lt_of_not_ge h))
        simpa only [k,ite_eq_right h] using mul_le_mul_of_nonpos_left hB.2 h'
    have hc : ((c*k/(2*C):ℤ):ℝ)*(2*(C:ℝ)) ≤ (c:ℝ)*(k:ℝ) := by
      exact_mod_cast Int.ediv_mul_le (c*k) h₂.ne'
    have hf : (c:ℝ)*((S:ℝ)*m^(n-1)) =
        ((v:ℝ)/10^12*(m^n+(n:ℝ)*m^(n-1)*(p-m)) * ((S:ℝ)*10^12))*(2*(C:ℝ)) := by
      have hm : m^n=m^(n-1)*m := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
      rw [hm]
      unfold c m p
      push_cast
      field_simp [C0.ne']
    change ((c*k/(2*C):ℤ):ℝ) ≤
      (v:ℝ)/10^12*(m^n+(n:ℝ)*m^(n-1)*(p-m))*((S:ℝ)*10^12)
    apply le_of_mul_le_mul_right _ (by positivity : 0<2*(C:ℝ))
    exact hc.trans (hb.trans_eq hf)
  · simp only [polyLower,hn,hv,ite_false,numericBentPower,vSign,Int.cast_mul]
    have hv' : (v:ℝ)≤0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hv))
    have hB := (powerBox_sound hS (scaleBox_sound hC (S:=S) (a:=x)) n).2
    convert mul_le_mul_of_nonpos_left hB hv' using 1
    ring

def polyAxisLower {I : Type} [Fintype I] (kv : I→ℕ×ℤ) (m x : ℝ) :=
  ∑ j, numericBentPower (((kv j).2:ℝ)/10^12) m x (kv j).1

theorem polyAxis_convex {I : Type} [Fintype I] (kv : I→ℕ×ℤ)
    {s t m x₀ x₁ x : ℝ}
    (hs : 0≤s) (ht : 0≤t) (hst : s+t=1) (hm : 0≤m)
    (hx₀ : 0≤x₀) (hx₁ : 0≤x₁) (hx : x=s*x₀+t*x₁) :
    s*polyAxisLower kv m x₀+t*polyAxisLower kv m x₁ ≤
      ∑ j, ((kv j).2:ℝ)/10^12*x^(kv j).1 := by
  unfold polyAxisLower
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun j _ => numericBentPower_lower_chord hm hx₀ hx₁ hs ht hst hx (kv j).1

theorem polyEntry {I : Type} [Fintype I] (kv : I→ℕ×ℤ)
    {S C a b x d : ℤ} (hC : 0<C) (hS : 0<S)
    (hd : d*S≤∑ j, polyLower S C x (a+b) (kv j).1 (kv j).2) :
    (d:ℝ)/10^12 ≤ polyAxisLower kv (mid C a b) (coord C x) := by
  have hSn : 0<(S:ℝ) := by exact_mod_cast hS
  have hp : (d:ℝ)*(S:ℝ)≤∑ j, (polyLower S C x (a+b) (kv j).1 (kv j).2:ℝ) := by exact_mod_cast hd
  have hL := div_le_div_of_nonneg_right hp (show 0≤(S:ℝ)*10^12 by positivity)
  rw [sum_div] at hL
  have hG : (d:ℝ)*(S:ℝ)/((S:ℝ)*10^12)=(d:ℝ)/10^12 := by field_simp [hSn.ne']
  rw [hG] at hL
  refine hL.trans (sum_le_sum fun j _ => ?_)
  simpa only [mid,coord,Int.cast_add] using polyLower_sound (x:=x) (z:=a+b) hS hC (kv j).1 (kv j).2

#print axioms scaleBox_sound
#print axioms polyLower_sound
#print axioms polyAxis_convex
#print axioms polyEntry
end Response.SATSign.DotMoment.NumericAxis

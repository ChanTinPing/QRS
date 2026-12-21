module

public import SATEnergyPairedDerivative
@[expose] public section

/-! Exact stationary leaf resampling identity on a genuine one-leaf path.
The denominator's sign is not used, and constant physical maps are allowed.
This is the deterministic part of XXI(2), before an Efron--Stein sum. -/
noncomputable section
namespace Response.SATModel.EnergyBridge

structure LeafMobius where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace LeafMobius

variable (T S : LeafMobius)

def den (x : ℝ) : ℝ := T.c*x+T.d

def eval (x : ℝ) : ℝ := (T.a*x+T.b)/T.den x

def slope (x : ℝ) : ℝ := (T.a*T.d-T.b*T.c)/(T.den x)^2

def id : LeafMobius := ⟨1,0,0,1⟩

def comp : LeafMobius :=
  ⟨T.a*S.a+T.b*S.c,T.a*S.b+T.b*S.d,T.c*S.a+T.d*S.c,T.c*S.b+T.d*S.d⟩

theorem comp_den {x : ℝ} (hs : S.den x≠0) :
    (T.comp S).den x=T.den (S.eval x)*S.den x := by
  unfold eval den comp at *
  field_simp [hs]
  ring

theorem comp_eval {x : ℝ} (hs : S.den x≠0) (ht : T.den (S.eval x)≠0) :
    (T.comp S).eval x=T.eval (S.eval x) := by
  change ((T.comp S).a*x+(T.comp S).b)/(T.comp S).den x =
    (T.a*S.eval x+T.b)/T.den (S.eval x)
  rw [comp_den _ _ hs]
  have hp : (T.comp S).a*x+(T.comp S).b=(T.a*S.eval x+T.b)*S.den x := by
    unfold eval den comp at *
    field_simp [hs]
    ring
  rw [hp]
  field_simp [hs,ht]

theorem comp_slope {x : ℝ} (hs : S.den x≠0) (ht : T.den (S.eval x)≠0) :
    (T.comp S).slope x=T.slope (S.eval x)*S.slope x := by
  unfold slope
  rw [comp_den _ _ hs]
  field_simp [hs,ht]
  simp only [comp]
  ring

theorem secant_sq {x y : ℝ} (hx : T.den x≠0) (hy : T.den y≠0) :
    (T.eval x-T.eval y)^2=(x-y)^2*|T.slope x*T.slope y| := by
  have hn : 0≤T.slope x*T.slope y := by
    unfold slope
    rw [div_mul_div_comm,← sq]
    positivity
  rw [abs_of_nonneg hn]
  unfold eval slope
  field_simp [hx,hy]
  unfold den
  ring

theorem secant_sq_le (x y : ℝ) (hx : T.den x≠0) (hy : T.den y≠0) :
    (T.eval x-T.eval y)^2≤(x-y)^2*(T.slope x^2+T.slope y^2)/2 := by
  rw [secant_sq _ hx hy]
  have hp : |T.slope x*T.slope y| ≤ (T.slope x^2+T.slope y^2)/2 := by
    rw [abs_mul,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    have h := sq_nonneg (|T.slope x|-|T.slope y|)
    rw [sub_sq,sq_abs,sq_abs] at h
    linarith
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hp (sq_nonneg _)

def positiveSign (U V C b : ℝ) : LeafMobius := ⟨b*C,U,-(b*V),1⟩

def negativeSign (V b : ℝ) : LeafMobius := ⟨-(b*V),V,-(b*V),1⟩

theorem positiveSign_eval (U V C b x : ℝ) :
    (positiveSign U V C b).eval x=(U+x*b*C)/(1-x*b*V) := by
  unfold positiveSign eval den
  congr 1 <;> ring

theorem negativeSign_eval (V b x : ℝ) :
    (negativeSign V b).eval x=(1-x*b)*V/(1-x*b*V) := by
  unfold negativeSign eval den
  congr 1 <;> ring

theorem positiveSign_slope (U V C b x : ℝ) (hc : C=1-U-V) :
    (positiveSign U V C b).slope x=b*(1-U)*(1-V)/(1-x*b*V)^2 := by
  unfold positiveSign slope den
  congr 2 <;> rw [hc] <;> ring

theorem negativeSign_slope (V b x : ℝ) :
    (negativeSign V b).slope x= -b*V*(1-V)/(1-x*b*V)^2 := by
  unfold negativeSign slope den
  congr 2 <;> ring

#print axioms comp_slope
#print axioms secant_sq
#print axioms secant_sq_le
#print axioms positiveSign_slope
#print axioms negativeSign_slope
end LeafMobius
end Response.SATModel.EnergyBridge
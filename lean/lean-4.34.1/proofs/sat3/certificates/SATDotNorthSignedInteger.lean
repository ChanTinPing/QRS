module

public import SATDotNorthSignedWindow
@[expose] public section

/-! Division-free scalar checks. Price and fixed / variable charges all
have denominator Y²; the recorded integer price includes the multiplier.
A root x is accepted by two squarings, without evaluating a square root. -/
namespace Response.SATSign.Middle.NorthFinite.RayInt
open Real

def baseOK (G b Y n v t x row price fixed : ℤ) : Prop :=
  3*G*v*((row-price)*t-fixed*Y) ≤ ((2*G-3*b)*x + (G-3*b)*n)*(x-n)^2

def gradNum (G b Y n v x row price : ℤ) : ℤ :=
  (2*row-price)*(2*v*G*x) - Y*slopeNum G b n x

def curNum (G b Y n m x : ℤ) : ℤ :=
  Y*((2*G-3*b)*(2*x+m)*m - 3*b*n^2)

def curDen (G v m x : ℤ) : ℤ := 6*G*m*(x+m+2)^2*v

def sqrtOK (Y n y x : ℤ) : Prop := 0 ≤ x ∧ x^2 ≤ n^2+y*Y ∧ n^2+y*Y ≤ (x+1)^2

theorem sqrt_ok {Y n y x : ℤ} (hY : 0 < Y) (h : sqrtOK Y n y x) :
    Bracket (decodeZ Y n) (decodeZ Y y) (decodeZ Y x) (decodeZ Y (x+1)) := by
  have hY' : (0:ℝ) < Y := by exact_mod_cast hY
  have hx : (0:ℝ) ≤ x := by exact_mod_cast h.1
  have h₁ : (x:ℝ)^2 ≤ (n:ℝ)^2 + (y:ℝ)*Y := by exact_mod_cast h.2.1
  have h₂ : (n:ℝ)^2 + (y:ℝ)*Y ≤ ((x:ℝ)+1)^2 := by exact_mod_cast h.2.2
  unfold Bracket decodeZ
  push_cast
  refine ⟨by positivity,by positivity,?_,?_⟩
  · field_simp
    linarith only [h₁]
  field_simp
  linarith only [h₂]

theorem base_ok {G b Y n v t x row price fixed : ℤ} (hG : 0 < G) (hY : 0 < Y)
    (hv : 0 < v) (h : baseOK G b Y n v t x row price fixed) :
    decodeZ Y t * decodeZ (Y*Y) row -
      (1/(v:ℝ))*loss (1-decodeZ G b) (decodeZ Y x) (decodeZ Y n) -
      decodeZ (Y*Y) price * decodeZ Y t ≤ decodeZ (Y*Y) fixed := by
  have hY' : (0:ℝ) < Y := by exact_mod_cast hY
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  unfold baseOK at h
  have h' : 3*(G:ℝ)*v*(((row:ℝ)-price)*t-(fixed:ℝ)*Y) ≤
      ((2*(G:ℝ)-3*b)*x + ((G:ℝ)-3*b)*n)*((x:ℝ)-n)^2 := by exact_mod_cast h
  unfold loss decodeZ
  push_cast
  field_simp
  linarith only [h']

theorem grad_ok {G b Y n v x row price : ℤ}
    (hG : 0 < G) (hY : 0 < Y) (hv : 0 < v) (hx : 0 < x) :
    (gradNum G b Y n v x row price:ℝ) / (slopeDen G Y v x:ℝ) =
    (2*decodeZ (Y*Y) row-decodeZ (Y*Y) price -
      (1/(v:ℝ))*lossSlope (1-decodeZ G b) (decodeZ Y x) (decodeZ Y n))*Y := by
  have hY' : (0:ℝ) < Y := by exact_mod_cast hY
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  rw [← decode_slope hG hY hv hx]
  unfold gradNum slopeDen decodeZ
  push_cast
  field_simp

theorem cur_ok {G b Y n v m x : ℤ}
    (hG : 0 < G) (hY : 0 < Y) (hv : 0 < v) (hm : 0 < m) (hx : 0 ≤ x) :
    (curNum G b Y n m x:ℝ)/(curDen G v m x:ℝ) =
      (1/(v:ℝ))*rawCurve (1-decodeZ G b) (decodeZ Y n) (decodeZ Y x)
        (decodeZ Y (x+1)) (decodeZ Y m) (decodeZ Y (m+1)) := by
  have hY' : (0:ℝ) < Y := by exact_mod_cast hY
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hx' : (0:ℝ) ≤ x := by exact_mod_cast hx
  unfold curNum curDen rawCurve decodeZ
  push_cast
  rw [show ((x:ℝ)+1)/Y+((m:ℝ)+1)/Y = ((x:ℝ)+m+2)/Y by ring]
  field_simp
  ring

#print axioms cur_ok
#print axioms base_ok
#print axioms grad_ok
end Response.SATSign.Middle.NorthFinite.RayInt
namespace Response.SATSign.Middle.NorthFinite.RayInt

/-- g/h is the outward gradient multiplied by Y, a/b the direction
row height, k/l a lower bound on weighted curvature, D integer units. -/
def feeOK (g h a b k l D F : ℤ) : Prop :=
  0 ≤ k ∧ D*g ≤ F*h ∧
  (D^2*a*h-(F*h-D*g)*b)*l ≤ D^2*k*h*b

theorem fee_ok {g h a b k l D F Y : ℤ} (hY : 0 < Y)
    (hh : 0 < h) (hb : 0 < b) (hl : 0 < l) (hd : 0 ≤ D) (hf : 0 ≤ F)
    (he : feeOK g h a b k l D F) {G : ℝ}
    (hg : (g:ℝ)/h = G*Y) :
    shortFee G ((a:ℝ)/b) ((k:ℝ)/l) (decodeZ Y D) ≤ decodeZ (Y*Y) F := by
  have hY' : (0:ℝ) < Y := by exact_mod_cast hY
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hd' : (0:ℝ) ≤ D := by exact_mod_cast hd
  have hf' : (0:ℝ) ≤ F := by exact_mod_cast hf
  have h₀ : (D:ℝ)*g ≤ (F:ℝ)*h := by exact_mod_cast he.2.1
  have h₁ : ((D:ℝ)^2*a*h-((F:ℝ)*h-(D:ℝ)*g)*b)*l ≤ (D:ℝ)^2*k*h*b := by
    exact_mod_cast he.2.2
  have hG : G = (g:ℝ)/h/Y := (eq_div_iff hY'.ne').mpr hg.symm
  unfold shortFee decodeZ
  rw [hG,mul_max_of_nonneg _ _ (div_nonneg hd' hY'.le),mul_zero]
  push_cast
  refine max_le (by positivity) ?_
  rcases le_total ((a:ℝ)/b - (k:ℝ)/l) 0 with hx|hx
  · rw [max_eq_left hx,zero_mul,add_zero]
    field_simp
    linarith only [h₀]
  rw [max_eq_right hx]
  field_simp
  linarith only [h₁]

#print axioms fee_ok
end Response.SATSign.Middle.NorthFinite.RayInt

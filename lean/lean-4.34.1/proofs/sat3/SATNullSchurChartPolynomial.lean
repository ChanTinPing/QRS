module

public import SATNullSchurChart
@[expose] public section

/-! Clear every positive denominator in the actual Schur chart price
test. The resulting expression uses only integer polynomial operations. -/

noncomputable section
namespace Response.SATSign
open Finset Set

private def schurBasisHomogeneous {R : Type*} [Add R] [Mul R] [Pow R ℕ]
    (basis : SchurNullBasis) (M L U V A B : R) : R :=
  match basis with
  | .output k => (U^k.val+V^k.val)*M^(12-k.val)*L^4
  | .arm i j => M^12*(A^i.val*B^j.val*L^(4-i.val)+A^j.val*B^i.val*L^(4-j.val))

private def schurPolynomialSum {R : Type*} [Add R] [NatCast R] (f : ℕ→R) : ℕ→R
  | 0 => ((0:ℕ):R)
  | n+1 => schurPolynomialSum f n+f n

private theorem schurPolynomialSum_eq {f : ℕ→ℝ} (n : ℕ) :
    schurPolynomialSum f n=∑ k∈range n, f k := by
  induction n with
  | zero => simp [schurPolynomialSum]
  | succ n ih => rw [schurPolynomialSum,sum_range_succ,ih]

private def schurPriceHomogeneous {R : Type*} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R] [IntCast R]
    (row : SchurNullNodeRow) (s x : R) : R :=
  schurPolynomialSum (fun k => (row.coeffUnits.getD k 0:R)*
    schurBasisHomogeneous (nullSchurNodeBasis k) ((1:ℕ)+x) ((1:ℕ)+x-s*x)
      ((1:ℕ)+x-s) (s*x) (s*((1:ℕ)-x)) ((1:ℕ)-x)) 27

private def schurMomentNumerator {R : Type*} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]
    (three : Bool) (Q Z M U V : R) : R :=
  let A := M-U
  let B := M-V
  let T := Z*M-(Z-Q)*V
  if three then
    (Z*B)^3*(((250:ℕ):R)*T^3+((1160:ℕ):R)*(Q*A)*T^2-((520:ℕ):R)*(Q*A)^2*T+((110:ℕ):R)*(Q*A)^3)+
    (Q*V)^3*(((250:ℕ):R)*T^3+((1160:ℕ):R)*(Z*B)*T^2-((520:ℕ):R)*(Z*B)^2*T+((110:ℕ):R)*(Z*B)^3)
  else
    A*B^2*Z^3*(((1000:ℕ):R)*T^2-((602:ℕ):R)*(Q*A)*T+((215:ℕ):R)*(Q*A)^2)+
    Q*Z^2*V^2*B*(((1000:ℕ):R)*T^2-((602:ℕ):R)*(Z*B)*T+((215:ℕ):R)*(Z*B)^2)

private def schurMomentDenominator {R : Type*} [Sub R] [Mul R] [Pow R ℕ]
    (three : Bool) (Q Z M V : R) : R :=
  (Z*M-(Z-Q)*V)^(if three then 6 else 5)

def nullSchurChartPolynomial {R : Type*} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R] [IntCast R]
    (row : SchurNullNodeRow) (three : Bool) (s x : R) : R :=
  let Z : R := ((10^6:ℕ):R)
  let Q := Z-(row.yUnits:R)
  let M := ((1:ℕ):R)+x
  let L := ((1:ℕ):R)+x-s*x
  let U := ((1:ℕ):R)+x-s
  let V := s*x
  let Du := schurMomentDenominator three Q Z M V
  let Dv := schurMomentDenominator three Q Z M U
  ((1000:ℕ):R)*schurPriceHomogeneous row s x*Du*Dv-
    ((10^12:ℕ):R)*M^12*L^4*(schurMomentNumerator three Q Z M U V*Dv+
      schurMomentNumerator three Q Z M V U*Du)

theorem nullSchurChartPolynomial_eval {R S : Type*}
    [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R] [IntCast R]
    [Add S] [Sub S] [Mul S] [Pow S ℕ] [NatCast S] [IntCast S]
    (φ : R→S) (hn : ∀ n : ℕ, φ (n:R)=(n:S)) (hi : ∀ n : ℤ, φ (n:R)=(n:S))
    (ha : ∀ a b, φ (a+b)=φ a+φ b) (hs : ∀ a b, φ (a-b)=φ a-φ b)
    (hm : ∀ a b, φ (a*b)=φ a*φ b) (hp : ∀ a (n : ℕ), φ (a^n)=(φ a)^n)
    (row : SchurNullNodeRow) (three : Bool) (s x : R) :
    φ (nullSchurChartPolynomial row three s x)=nullSchurChartPolynomial row three (φ s) (φ x) := by
  have hSum (f : ℕ→R) (n : ℕ) :
      φ (schurPolynomialSum f n)=schurPolynomialSum (fun k=>φ (f k)) n := by
    induction n with
    | zero => simp only [schurPolynomialSum,hn]
    | succ n ih => simp only [schurPolynomialSum,ha,ih]
  have hBasis (b : SchurNullBasis) (M L U V A B : R) :
      φ (schurBasisHomogeneous b M L U V A B)=
        schurBasisHomogeneous b (φ M) (φ L) (φ U) (φ V) (φ A) (φ B) := by
    cases b <;> simp only [schurBasisHomogeneous,ha,hm,hp]
  have hPrice (S X : R) : φ (schurPriceHomogeneous row S X)=schurPriceHomogeneous row (φ S) (φ X) := by
    simp only [schurPriceHomogeneous,hSum,hm,hi,hn,ha,hs,hBasis]
  have hNum (Q Z M U V : R) : φ (schurMomentNumerator three Q Z M U V)=
      schurMomentNumerator three (φ Q) (φ Z) (φ M) (φ U) (φ V) := by
    cases three
    · simp only [schurMomentNumerator,Bool.false_eq_true,ite_false,ha,hs,hm,hp,
        hn 1000,hn 602,hn 215]
    · simp only [schurMomentNumerator,ite_true,ha,hs,hm,hp,hn 250,hn 1160,hn 520,hn 110]
  have hDen (Q Z M V : R) : φ (schurMomentDenominator three Q Z M V)=
      schurMomentDenominator three (φ Q) (φ Z) (φ M) (φ V) := by
    simp only [schurMomentDenominator,hp,hm,hs]
  simp only [nullSchurChartPolynomial,hn,ha,hs,hm,hp,hPrice,hNum,hDen]

private theorem pow_mul_div_pow {X D : ℝ} {n k : ℕ} (h : k≤n) (hD : D≠0) :
    D^n*(X/D)^k=D^(n-k)*X^k := by
  rw [div_pow,show D^n = D^(n-k)*D^k by rw [← pow_add,Nat.sub_add_cancel h]]
  field_simp [hD]

private theorem schurBasisHomogeneous_eq (basis : SchurNullBasis) {s x : ℝ}
    (hM : 1+x≠0) (hL : 1+x-s*x≠0) :
    schurBasisHomogeneous basis (1+x) (1+x-s*x) (1+x-s) (s*x) (s*(1-x)) (1-x) =
      2*(1+x)^12*(1+x-s*x)^4*nullSchurChartBasis basis s x := by
  cases basis with
  | output k =>
    have hk := k.isLt
    have hU := pow_mul_div_pow (X:=1+x-s) (D:=1+x) (n:=12) (by omega : k.val≤12) hM
    have hV := pow_mul_div_pow (X:=s*x) (D:=1+x) (n:=12) (by omega : k.val≤12) hM
    simp only [schurBasisHomogeneous,nullSchurChartBasis,nullSchurChartU,nullSchurChartV]
    rw [add_mul,add_mul]
    rw [show (1+x-s)^k.val*(1+x)^(12-k.val)=(1+x)^12*((1+x-s)/(1+x))^k.val by rw [hU,mul_comm],
      show (s*x)^k.val*(1+x)^(12-k.val)=(1+x)^12*(s*x/(1+x))^k.val by rw [hV,mul_comm]]
    ring
  | arm i j =>
    have hi := i.isLt
    have hj := j.isLt
    have hI := pow_mul_div_pow (X:=s*(1-x)) (D:=1+x-s*x) (n:=4) (by omega : i.val≤4) hL
    have hJ := pow_mul_div_pow (X:=s*(1-x)) (D:=1+x-s*x) (n:=4) (by omega : j.val≤4) hL
    unfold schurBasisHomogeneous nullSchurChartBasis nullSchurChartArmA nullSchurChartArmB
    calc
      _ = (1+x)^12*((1+x-s*x)^4*(s*(1-x)/(1+x-s*x))^i.val*(1-x)^j.val+
          (1+x-s*x)^4*(s*(1-x)/(1+x-s*x))^j.val*(1-x)^i.val) := by rw [hI,hJ]; ring
      _ = _ := by ring

private theorem schurPriceHomogeneous_eq (row : SchurNullNodeRow) {s x : ℝ}
    (hM : 1+x≠0) (hL : 1+x-s*x≠0) :
    schurPriceHomogeneous row s x=2*10^12*(1+x)^12*(1+x-s*x)^4*row.chartPrice s x := by
  unfold schurPriceHomogeneous SchurNullNodeRow.chartPrice
  rw [schurPolynomialSum_eq]
  simp only [Nat.cast_one]
  simp_rw [schurBasisHomogeneous_eq _ hM hL]
  have hEq (k : ℕ) :
      (row.coeffUnits.getD k 0:ℝ)*(2*(1+x)^12*(1+x-s*x)^4*nullSchurChartBasis (nullSchurNodeBasis k) s x)=
      (2*(1+x)^12*(1+x-s*x)^4)*((row.coeffUnits.getD k 0:ℝ)*nullSchurChartBasis (nullSchurNodeBasis k) s x) := by
    ring
  simp_rw [hEq]
  rw [← mul_sum]
  ring

set_option maxRecDepth 4096 in
private theorem schurMomentNumerator_eq (three : Bool) {Q Z M U V : ℝ}
    (hZ : Z≠0) (hM : M≠0) (hT : Z*M-(Z-Q)*V≠0) :
    schurMomentNumerator three Q Z M U V =
      1000*schurMomentDenominator three Q Z M V*nullSchurRead three (Q/Z) (U/M) (V/M) := by
  let T := Z*M-(Z-Q)*V
  have hT' : T≠0 := hT
  have hd : 1-(1-Q/Z)*(V/M)=T/(Z*M) := by unfold T; field_simp [hZ,hM]
  have hz : (1-V/M)/(T/(Z*M))=Z*(M-V)/T := by field_simp [hT',hZ,hM]
  have hu : (Q/Z)*(1-U/M)/(T/(Z*M))=Q*(M-U)/T := by field_simp [hT',hZ,hM]
  have hz' : 1-Z*(M-V)/T=Q*V/T := by
    field_simp [hT']
    unfold T
    ring
  cases three
  · simp only [nullSchurRead,schurMomentNumerator,schurMomentDenominator,Bool.false_eq_true,ite_false,
      nullSchurTwoRead,hd,hz,hu]
    change _ = 1000*T^5*_
    unfold nullSchurP₂
    field_simp [hT',hZ,hM]
    unfold T
    ring
  · simp only [nullSchurRead,schurMomentNumerator,schurMomentDenominator,ite_true,
      nullSchurThreeRead,hd,hz,hu,hz']
    change _ = 1000*T^6*_
    unfold nullSchurP₃
    field_simp [hT',hZ,hM]
    unfold T
    ring

/-- Nonnegativity of the polynomial on the square implies the pointwise
price comparison. All factors cleared here are strictly positive at
the proper nodes. -/
theorem nullSchurChartPolynomial_sound (row : SchurNullNodeRow) (three : Bool)
    (hY : row.yUnits<10^6) {s x : ℝ} (hs : s∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1)
    (hP : 0≤nullSchurChartPolynomial (R:=ℝ) row three s x) :
    nullSchurChartRead three row.q s x≤row.chartPrice s x := by
  let Z : ℝ := 1000000
  let Y : ℝ := row.yUnits
  let Q := Z-Y
  let M := 1+x
  let L := 1+x-s*x
  let U := 1+x-s
  let V := s*x
  let Du := schurMomentDenominator three Q Z M V
  let Dv := schurMomentDenominator three Q Z M U
  have hM : 0<M := by unfold M; linarith only [hx.1]
  have hL : 0<L := by unfold L; nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hs.2)]
  have hY₀ : 0≤Y := by unfold Y; positivity
  have hQ : 0<Q := sub_pos.mpr (by
    change (row.yUnits:ℝ)<1000000
    norm_num at hY
    exact_mod_cast hY)
  have hU : U≤M := by unfold U M; linarith only [hs.1]
  have hV : V≤M := by
    unfold V M
    linarith only [mul_le_of_le_one_left hx.1 hs.2]
  have hT (a : ℝ) (ha : a≤M) : 0<Z*M-(Z-Q)*a := by
    have hE : Z*M-(Z-Q)*a=Q*M+Y*(M-a) := by unfold Q; ring
    rw [hE]
    exact add_pos_of_pos_of_nonneg (mul_pos hQ hM) (mul_nonneg hY₀ (sub_nonneg.mpr ha))
  have hDu : 0<Du := pow_pos (hT V hV) _
  have hDv : 0<Dv := pow_pos (hT U hU) _
  have hZ : Z≠0 := by unfold Z; norm_num
  unfold nullSchurChartPolynomial at hP
  push_cast at hP
  rw [show (1000000000000:ℝ)=10^12 by norm_num] at hP
  change 0≤1000*schurPriceHomogeneous row s x*Du*Dv-
    10^12*M^12*L^4*(schurMomentNumerator three Q Z M U V*Dv+
      schurMomentNumerator three Q Z M V U*Du) at hP
  rw [schurPriceHomogeneous_eq row hM.ne' hL.ne',
    schurMomentNumerator_eq three hZ hM.ne' (hT V hV).ne',
    schurMomentNumerator_eq three hZ hM.ne' (hT U hU).ne'] at hP
  have hq : Q/Z=row.q := by
    unfold Q Z Y SchurNullNodeRow.q
    ring
  rw [hq] at hP
  change 0≤1000*(2*10^12*M^12*L^4*row.chartPrice s x)*Du*Dv-
    10^12*M^12*L^4*(1000*Du*nullSchurRead three row.q (U/M) (V/M)*Dv+
      1000*Dv*nullSchurRead three row.q (V/M) (U/M)*Du) at hP
  let C := 2*10^15*M^12*L^4*Du*Dv
  have hC : 0<C := by unfold C; positivity
  have hEq :
      C*(row.chartPrice s x-nullSchurChartRead three row.q s x)=
      1000*(2*10^12*M^12*L^4*row.chartPrice s x)*Du*Dv-
        10^12*M^12*L^4*(1000*Du*nullSchurRead three row.q (U/M) (V/M)*Dv+
          1000*Dv*nullSchurRead three row.q (V/M) (U/M)*Du) := by
    unfold C nullSchurChartRead nullSchurSymRead nullSchurChartU nullSchurChartV
    ring
  rw [← hEq] at hP
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hP hC)

end Response.SATSign

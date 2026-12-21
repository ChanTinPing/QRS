module

public import SATDotRayRowBound
public import NorthKernelRows
@[expose] public section

namespace Response.SATSign.Middle.NorthFinite.Atom.Markov
open Pack PackBill
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1600

def budget (c : ℕ) := c + 2^20 * K58^2
def cutNum (p c : ℕ) := 640018*132289363*(10000*PC*budget c + 3*p*K58^3)
def cutDen (p s : ℕ) := 100*10000*p*K58^3*(s+2)*(s+1)
def cutPay (p c s : ℕ) := cutNum p c / cutDen p s + 1

theorem cutPay_ok (p c s : ℕ) (hp : 0 < p) :
    scaleEta * (((budget c:ℝ) / (K58:ℝ)^3) / cost p + 0.00030) ≤
      decodeZ rayY (cutPay p c s:ℤ) * weight s := by
  have h₁ : 0 < cutDen p s := by unfold cutDen K58;positivity
  have h₂ : cutNum p c ≤ cutPay p c s * cutDen p s := by
    have ha := Nat.mod_add_div (cutNum p c) (cutDen p s)
    have hb := Nat.mod_lt (cutNum p c) h₁
    rw [mul_comm] at ha
    rw [cutPay,add_mul,one_mul]
    omega
  have hr : (cutNum p c:ℝ) ≤ (cutPay p c s:ℝ) * (cutDen p s:ℝ) := by exact_mod_cast h₂
  unfold cutNum cutDen at hr
  unfold scaleEta cost decodeZ rayY weight
  have hk := K_pos
  push_cast at hr ⊢
  norm_num [PC] at hr ⊢
  field_simp
  linarith only [hr]

def feeDigit (cash s t : ℕ) :=
  ((cash >>> (192*(97*t+s))) % (2^192))
theorem fee_eq (s t : ℕ) (hs : s < 97) (ht : t < 27) :
    feeDigit (∑ i, packet i) s t = cells s t := by
  rw [←read_fee hs ht,feeDigit,Nat.shiftRight_eq_div_pow]
  let n := ∑ i, packet i
  change n / 2^(192*(97*t+s)) % 2^192 = digit radix (n/(radix^97)^t % radix^97) s
  apply Eq.trans _ (digit_reduce (x:=n/(radix^97)^t) (B:=radix) (i:=s) (y:=n/(radix^97)^t % radix^97)
    (Nat.mod_mod_of_dvd _ (pow_dvd_pow radix hs)).symm)
  rw [digit,Nat.div_div_eq_div_mul,radix,pow_mul (2:ℕ) 192,←pow_mul (2^192:ℕ),pow_add]

noncomputable def toll (i : RayIndex) : ℝ := Schur.diagonal (rayS i, rayT i)
def tax (c s t : ℕ) := cutPay (costAt (group (s+2)) t) (feeDigit c s t) s

theorem tax_ok (i : RayIndex) : scaleEta * (toll i + 0.00030) ≤
    decodeZ rayY (tax (∑ j, packet j) (rayS i) (rayT i):ℤ) * weight (rayS i) := by
  have hs : rayS i < 96 := by unfold rayS;omega
  have ht : rayT i < 26 := by unfold rayT;omega
  have ha := Schur.pp (rayS i,rayT i)
  simp only [Schur.price,bill,min_eq_left ht.le] at ha
  have hp : 0 < costAt (group (rayS i+2)) (rayT i) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at ha
    norm_num [cost] at ha
  have he : Schur.kept (rayS i,rayT i) := ⟨hs,ht⟩
  rw [tax,fee_eq _ _ (by omega) (by omega)]
  refine le_trans ?_ (cutPay_ok _ _ _ hp)
  apply mul_le_mul_of_nonneg_left _ (by unfold scaleEta; positivity)
  simp only [toll,Schur.diagonal,he,ite_true,Schur.price,bill,min_eq_left ht.le]
  apply add_le_add_left
  exact div_le_div_of_nonneg_right
    (low_average hfull hlast hsub (s:=rayS i+1) (t:=rayT i) (by omega) ht.le) ha.le

#print axioms tax_ok
end Response.SATSign.Middle.NorthFinite.Atom.Markov

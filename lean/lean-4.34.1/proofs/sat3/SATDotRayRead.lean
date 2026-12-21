module

public import SATDotRayTriple
public import SATDotRayPhysical
@[expose] public section

/-! Bound the real kernel using a natural-number readout: no negative
input words or reliance on cancellation of rounding errors. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom
open Pack Finset
set_option maxRecDepth 4096
set_option exponentiation.threshold 1200

def ca (s r : ℕ) (h : Fin (s+1)) : ℕ :=
  (s+2).choose (h.val+2) * r.choose h.val

def cb (t l : ℕ) (j : Fin (t+1)) : ℕ :=
  t.choose j.val * l.choose j.val

def grid : ℕ := 2^368
def bias : ℕ := 2^369
def lane : ℕ := 2^640

def UpTable (M : ℕ → ℕ → ℕ → ℝ) (s t r l : ℕ)
    (F : Fin (s+t+1) → ℕ) : Prop :=
  ∀ k : Fin (s+t+1), k.val ≤ r+l →
    M (s+t-k.val) (r+l-k.val) (k.val+2) * (grid:ℝ) + bias ≤ (F k:ℝ)

def readNat (A B Z q : ℕ) := ((A*B*Z) >>> (640*q)) % lane

theorem readNat_eq (A B Z q : ℕ) :
    readNat A B Z q = digit lane (A*B*Z) q := by
  rw [readNat,digit,Nat.shiftRight_eq_div_pow,lane,pow_mul]

theorem read_le (M : ℕ → ℕ → ℕ → ℝ) (s t r l : ℕ)
    (F : Fin (s+t+1) → ℕ) (hs : s+t ≤ 122)
    (ha : (∑ h,ca s r h)*(∑ j,cb t l j) ≤ 2^248)
    (hf : ∀ k, F k ≤ 2^372)
    (hm : UpTable M s t r l F) :
    kernelRead M s t r l * (grid:ℝ) + (((∑ h,ca s r h)*(∑ j,cb t l j)*bias:ℕ):ℝ) ≤
      (readNat (forward lane (ca s r)) (forward lane (cb t l)) (reverse lane F) (s+t):ℝ) := by
  rw [readNat_eq,lane,triple_640 _ _ _ hs ha hf]
  unfold kernelRead
  simp only [←Fin.sum_univ_eq_sum_range,Nat.cast_sum,Nat.cast_mul,sum_mul,mul_sum]
  conv_lhs =>
    rhs
    rw [sum_comm]
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro h _
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro j _
  let k : Fin (s+t+1) := ⟨h.val+j.val,by omega⟩
  by_cases h₁ : h.val ≤ r
  · by_cases h₂ : j.val ≤ l
    · have e := hm k (by dsimp [k]; omega)
      have hp : 0 ≤ (ca s r h:ℝ) * (cb t l j:ℝ) := by positivity
      have hh := mul_le_mul_of_nonneg_left e hp
      rw [show s+t-k.val=s-h.val+(t-j.val) by dsimp [k]; omega,
          show r+l-k.val=r-h.val+(l-j.val) by dsimp [k]; omega,
          show k.val+2=h.val+2+j.val by dsimp [k]; omega] at hh
      simp only [ca,cb,Nat.cast_mul] at hh ⊢
      dsimp only [k] at hh
      linarith only [hh]
    · simp [cb,Nat.choose_eq_zero_of_lt (not_le.mp h₂)]
  · simp [ca,Nat.choose_eq_zero_of_lt (not_le.mp h₁)]

def checkWord (s t A B Z a b : ℕ) (target : ℤ) : Bool :=
  decide ((640018*132289363:ℤ) * (readNat A B Z (s+t):ℤ) ≤
    640018*132289363*((a*b*bias:ℕ):ℤ) +
     target * ((100*(s+2)*(s+1)*grid:ℕ):ℤ))

theorem read_compare (M : ℕ → ℕ → ℕ → ℝ) (s t r l : ℕ)
    (F : Fin (s+t+1) → ℕ) (hs : s+t ≤ 122)
    (ha : (∑ h,ca s r h)*(∑ j,cb t l j) ≤ 2^248)
    (hf : ∀ k, F k ≤ 2^372) (hm : UpTable M s t r l F) (target : ℤ)
    (ht : checkWord s t (forward lane (ca s r)) (forward lane (cb t l))
      (reverse lane F) (∑ h,ca s r h) (∑ j,cb t l j) target) :
    scaleEta * kernelRead M s t r l ≤ decodeZ rayY target * weight s := by
  have h := read_le M s t r l F hs ha hf hm
  let z := readNat (forward lane (ca s r)) (forward lane (cb t l)) (reverse lane F) (s+t)
  have he : (640018*132289363:ℝ) * (z:ℝ) ≤
     640018*132289363 * (((∑ h,ca s r h)*(∑ j,cb t l j)*bias:ℕ):ℝ) +
     (target:ℝ) * ((100*(s+2)*(s+1)*grid:ℕ):ℝ) := by
    have ht' := of_decide_eq_true ht
    exact_mod_cast ht'
  have hp : (0:ℝ)<(grid:ℝ) := by unfold grid; positivity
  apply le_of_mul_le_mul_right _ hp
  unfold scaleEta decodeZ rayY weight
  dsimp only [z] at he
  push_cast at h he ⊢
  linarith only [h,he]

#print axioms read_compare
end Response.SATSign.Middle.NorthFinite.Atom

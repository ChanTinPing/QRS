module

public import SATDotNorthPackList
@[expose] public section
/-! Kernel verification of signed int64 matrix rows via packed arithmetic. -/
namespace Response.SATSign.Middle.NorthFinite.Pack.Batch
open Finset
set_option maxHeartbeats 800000
set_option exponentiation.threshold 2500
set_option maxRecDepth 10000
private def runOf (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1+b*runOf b n

private theorem runOf_eq {b : ℕ} (hb : 1 < b) (n : ℕ) :
    (b^n-1)/(b-1) = runOf b n := by
  apply Nat.div_eq_of_eq_mul_left (by omega)
  induction n with
  | zero => simp [runOf]
  | succ n ih =>
    rw [runOf, add_mul, one_mul,mul_assoc,←ih,pow_succ,Nat.mul_sub_left_distrib,mul_one]
    have h : b ≤ b * b ^ n := Nat.le_mul_of_pos_right b (Nat.pow_pos (by omega))
    rw [mul_comm (b^n) b]
    omega

def mask (b t n : ℕ) := t*((b^n-1)/(b-1))

private theorem digit_next (b z i : ℕ) : digit b z (i+1) = digit b (z/b) i := by
  unfold digit
  rw [Nat.div_div_eq_div_mul,pow_succ']

theorem mask_digit {b t n : ℕ} (hb : 1 < b) (ht : t<b)
    {i : ℕ} (hi : i<n) : digit b (mask b t n) i = t := by
  unfold mask
  rw [runOf_eq hb]
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [runOf,mul_add,mul_one,mul_left_comm t b]
      simp [digit,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [runOf,mul_add,mul_one,mul_left_comm t b,digit_next,
          Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt ht,zero_add]
      exact ih (by omega)

theorem digit_and (w z u i : ℕ) :
    digit (2^w) (z &&& u) i = (digit (2^w) z i &&& digit (2^w) u i) := by
  simp only [←binary_read_eq_digit]
  change (((z &&& u) >>> (w*i)) % (2^w)) = (((z >>> (w*i)) % (2^w)) &&& ((u >>> (w*i)) % (2^w)))
  rw [Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem lanes_bounded {w t n z : ℕ} (hw : 1<2^w) (ht : t<2^w)
    (hz : (z &&& mask (2^w) t n)=z) {i : ℕ} (hi : i<n) :
    digit (2^w) z i ≤ t := by
  calc
    _ = digit (2^w) (z &&& mask (2^w) t n) i := by rw [hz]
    _ = (digit (2^w) z i &&& t) := by rw [digit_and,mask_digit hw ht hi]
    _ ≤ t := Nat.and_le_right

theorem digit_add {b a c i : ℕ}
    (h : ∀ j, j≤i → digit b a j+digit b c j < b) :
    digit b (a+c) i = digit b a i+digit b c i := by
  have h0 : a%b + c%b < b := by simpa [digit] using h 0 (Nat.zero_le i)
  have hb : 0 < b := by omega
  have e : a+c = a%b+c%b+b*(a/b+c/b) := by
    rw [mul_add]
    have h1 := Nat.mod_add_div a b
    have h2 := Nat.mod_add_div c b
    omega
  induction i generalizing a c with
  | zero =>
    rw [e]
    simp [digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
  | succ i ih =>
    rw [e,digit_next,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt h0,zero_add,
        digit_next b a,digit_next b c]
    apply ih
    · intro j hj
      simpa only [digit_next] using h (j+1) (by omega)
    · simpa [digit_next,digit] using h 1 (by omega)
    · rw [mul_add]
      have h1 := Nat.mod_add_div (a/b) b
      have h2 := Nat.mod_add_div (c/b) b
      omega

theorem digit_scale {b a k i : ℕ}
    (h : ∀ j, j≤i → digit b a j*k < b) :
    digit b (a*k) i = digit b a i*k := by
  induction i generalizing a with
  | zero =>
    have h0 : a%b*k<b := by simpa [digit] using h 0 (Nat.zero_le 0)
    have e : a*k=a%b*k+b*(a/b*k) := by rw [←mul_assoc,←add_mul,Nat.mod_add_div]
    rw [e]
    simp [digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 : a%b*k<b := by simpa [digit] using h 0 (Nat.zero_le _)
    have e : a*k=a%b*k+b*(a/b*k) := by rw [←mul_assoc,←add_mul,Nat.mod_add_div]
    rw [e,digit_next,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h0,zero_add,
        digit_next b a]
    apply ih
    intro j hj
    simpa only [digit_next] using h (j+1) (by omega)
abbrev Base : ℕ := 2^128
abbrev Size : ℕ := 1248
def splitWord (z e : ℕ) : ℕ :=
  (z >>> (64*e)) &&& mask Base (2^64-1) Size

def pick (z i : ℕ) : ℕ := digit (2^64) z i

theorem split_digit (z e : ℕ) {i : ℕ} (hi : i<Size) :
    digit Base (splitWord z e) i = pick z (2*i+e) := by
  unfold splitWord pick Base
  rw [digit_and, mask_digit (by decide) (by decide) hi,Nat.and_two_pow_sub_one_eq_mod,
      ← binary_read_eq_digit,←binary_read_eq_digit]
  change (((z >>> (64*e)) >>> (128*i))%(2^128))%(2^64) = (z >>> (64*(2*i+e)))%(2^64)
  rw [←Nat.shiftRight_add, Nat.mod_mod_of_dvd _ (show (2:ℕ)^64 ∣ 2^128 from pow_dvd_pow 2 (by decide))]
  congr 2
  omega

def signedVal (u : ℕ) : ℤ := if u<2^63 then u else (u:ℤ)-(2^64:ℕ)

def tags (u : ℕ) := (u >>> 63) &&& mask Base 1 Size
def negativePart (u : ℕ) := u &&& (tags u * (2^64-1))
def pos (u : ℕ) := u-negativePart u
def neg (u : ℕ) := tags u * 2^64 - negativePart u

def rowValid (u : ℕ) : Bool :=
  let p := pos u
  let n := neg u
  let s := tags u
  let w := mask Base (2^37-1) Size
  let m := s*(2^37-1)
  (p &&& w == p) && (n &&& w == n) && (s &&& mask Base 1 Size == s) &&
    (p &&& m == 0) && (n &&& m == n) &&
    (u+n == p + s * 2^64) && (p < Base^Size) && (n < Base^Size)

def vectorValid (x : ℕ) : Bool :=
  (x &&& mask Base (2^42-1) Size == x) && (x < Base^Size)

theorem row_decode {z e : ℕ} (h : rowValid (splitWord z e))
    {i : ℕ} (hi : i<Size) :
    let u := splitWord z e
    let a := signedVal (pick z (2*i+e))
    (digit Base (pos u) i : ℤ) = max a 0 ∧ (digit Base (neg u) i : ℤ) = max (-a) 0 := by
  let u := splitWord z e
  let p := pos u
  let n := neg u
  let s := tags u
  change rowValid u=true at h
  simp only [rowValid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hp,hn⟩,hs⟩,hpm⟩,hnm⟩,he⟩,_⟩,_⟩
  have pb {j : ℕ} (hj : j<Size) : digit Base p j ≤ 2^37-1 :=
    lanes_bounded (by decide) (by decide) hp hj
  have nb {j : ℕ} (hj : j<Size) : digit Base n j ≤ 2^37-1 :=
    lanes_bounded (by decide) (by decide) hn hj
  have sb {j : ℕ} (hj : j<Size) : digit Base s j ≤ 1 :=
    lanes_bounded (by decide) (by decide) hs hj
  have ub {j : ℕ} (hj : j<Size) : digit Base u j < 2^64 := by
    rw [show u=splitWord z e from rfl,split_digit _ _ hj]
    exact Nat.mod_lt _ (by decide)
  have sd {j : ℕ} (hj : j<Size) (k : ℕ) (hk : k≤2^64) :
      digit Base (s*k) j = digit Base s j*k := by
    apply digit_scale
    intro r hr
    exact lt_of_le_of_lt (Nat.mul_le_mul (sb (hr.trans_lt hj)) hk)
      (show (1:ℕ)*2^64<Base by decide)
  have hi' := sb hi
  have pi := pb hi
  have ni := nb hi
  have ui := ub hi
  have H : digit Base u i+digit Base n i=digit Base p i+digit Base s i*2^64 := by
    have E := congrArg (fun t=>digit Base t i) he
    change digit Base (u+n) i=digit Base (p + s*2^64) i at E
    rw [digit_add,digit_add,sd hi _ le_rfl] at E
    · exact E
    · intro j hj
      have hk := hj.trans_lt hi
      rw [sd hk _ le_rfl]
      have := pb hk
      have := sb hk
      unfold Base at *
      omega
    · intro j hj
      have hk := hj.trans_lt hi
      have := ub hk
      have := nb hk
      unfold Base at *
      omega
  have hp' := congrArg (fun t=>digit Base t i) hpm
  have hn' := congrArg (fun t=>digit Base t i) hnm
  change digit Base (p &&& s*(2^37-1)) i=digit Base 0 i at hp'
  change digit Base (n &&& s*(2^37-1)) i=digit Base n i at hn'
  rw [digit_and,sd hi _ (by decide)] at hp' hn'
  change (digit Base p i:ℤ) = max (signedVal (pick z (2*i+e))) 0 ∧
    (digit Base n i:ℤ) = max (-signedVal (pick z (2*i+e))) 0
  rw [←split_digit _ _ hi]
  change (digit Base p i:ℤ) = max (signedVal (digit Base u i)) 0 ∧
    (digit Base n i:ℤ) = max (-signedVal (digit Base u i)) 0
  rcases Nat.eq_zero_or_pos (digit Base s i) with h0|h1
  · rw [h0,zero_mul,Nat.and_zero] at hn'
    unfold signedVal
    split <;> omega
  · have h1' : digit Base s i=1 := by omega
    have pp : digit Base p i < 2^37 := by omega
    rw [h1',one_mul,Nat.and_two_pow_sub_one_of_lt_two_pow pp] at hp'
    change digit Base p i = digit Base 0 i at hp'
    have hz : digit Base 0 i=0 := by simp [digit]
    unfold signedVal
    split <;> omega

def okDot (a : ℕ) : Bool :=
  (a &&& mask Base (2^37-1) Size == a) && (a < Base^Size)
def fastDot (a x : ℕ) := ((a*x) >>> (128*1247)) % Base

theorem fastDot_eq {a x : ℕ} (ha : okDot a) (hx : vectorValid x) :
    fastDot a x =
    ∑ i : Fin Size, digit Base a i.val * digit Base x (1247-i.val) := by
  simp only [okDot,vectorValid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ha hx
  have h := middle_digit_dot (B:=Base) (K:=(2^37-1)*(2^42-1)) (k:=1247) (by decide)
    (fun i=>digit Base a i.val) (fun i=>digit Base x (1247-i.val))
    (fun i j=>Nat.mul_le_mul (lanes_bounded (by decide) (by decide) ha.1 i.isLt)
      (lanes_bounded (by decide) (by decide) hx.1 (by unfold Size; omega))) (by decide)
  rw [pack_digits_mod (by decide),pack_reverse_digits_mod (by decide),
    Nat.mod_eq_of_lt ha.2,Nat.mod_eq_of_lt hx.2] at h
  exact (binary_read_eq_digit 128 1247 (a*x)).trans h

def okRow (z : ℕ) := rowValid (splitWord z 0) && rowValid (splitWord z 1)
def okQuery (x : ℕ) := vectorValid (splitWord x 0) && vectorValid (splitWord x 1)
def signedRow (z j : ℕ) := signedVal (pick z j)
def vec (x j : ℕ) : ℤ := pick x (2495-j)

def side (plus : Bool) (u : ℕ) := if plus then pos u else neg u
def polarity (plus : Bool) (v : ℤ) := if plus then max v 0 else max (-v) 0

theorem sideOK {u : ℕ} (h : rowValid u) (plus : Bool) : okDot (side plus u) := by
  simp only [rowValid,okDot,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at *
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hp,hn⟩,_⟩,_⟩,_⟩,_⟩,hp'⟩,hn'⟩
  cases plus
  · exact ⟨hn,hn'⟩
  · exact ⟨hp,hp'⟩

def bilinear (plus : Bool) (z x : ℕ) : ℕ :=
  fastDot (side plus (splitWord z 0)) (splitWord x 1) +
  fastDot (side plus (splitWord z 1)) (splitWord x 0)

theorem sum_pairs (f : ℕ→ℤ) (d : ℕ) :
    (∑ i : Fin d, f (2*i.val)) + (∑ i : Fin d, f (2*i.val+1)) =
    ∑ i : Fin (2*d), f i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (2*i)) d,
      Fin.sum_univ_eq_sum_range (fun i => f (2*i+1)) d,Fin.sum_univ_eq_sum_range f]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ (n:=2*d+1), Finset.sum_range_succ (n:=2*d),
      Finset.sum_range_succ (n:=d),Finset.sum_range_succ (n:=d),←ih]
    ring

theorem bilinear_eq {z x : ℕ} (hz : okRow z) (hx : okQuery x) (plus : Bool) :
    (bilinear plus z x : ℤ) =
      ∑ i : Fin 2496, polarity plus (signedRow z i.val) * vec x i.val := by
  simp only [okRow,okQuery,Bool.and_eq_true] at hz hx
  unfold bilinear
  rw [fastDot_eq (sideOK hz.1 plus) hx.2,fastDot_eq (sideOK hz.2 plus) hx.1]
  let f := fun j => polarity plus (signedRow z j) * vec x j
  change _ = ∑ i : Fin (2*Size), f i.val
  rw [←sum_pairs f Size]
  push_cast
  have hrow {e : ℕ} (he : rowValid (splitWord z e)) (i : Fin Size) :
      (digit Base (side plus (splitWord z e)) i.val:ℤ) = polarity plus (signedRow z (2*i.val+e)) := by
    cases plus
    · exact (row_decode he i.isLt).2
    · exact (row_decode he i.isLt).1
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro i _
    have hv : 1247-i.val<Size := by unfold Size; omega
    rw [hrow hz.1 i,split_digit _ _ hv]
    unfold f vec
    have hi : i.val<1248 := i.isLt
    rw [show 2*(1247-i.val)+1=2495-2*i.val by omega, Nat.add_zero]
  · apply Finset.sum_congr rfl
    intro i _
    have hv : 1247-i.val<Size := by unfold Size; omega
    rw [hrow hz.2 i,split_digit _ _ hv]
    unfold f vec
    have hi : i.val<1248 := i.isLt
    rw [show 2*(1247-i.val)+0=2495-(2*i.val+1) by omega]
#print axioms bilinear_eq

def signed (z x : ℕ) : ℤ := (bilinear true z x:ℤ) - bilinear false z x
def absolute (z x : ℕ) : ℤ := (bilinear true z x:ℤ) + bilinear false z x

theorem signed_eq {z x : ℕ} (hz : okRow z) (hx : okQuery x) :
    signed z x = ∑ i : Fin 2496, signedRow z i.val * vec x i.val := by
  unfold signed
  rw [bilinear_eq hz hx, bilinear_eq hz hx,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←sub_mul]
  have h : polarity true (signedRow z i.val) - polarity false (signedRow z i.val) =
      signedRow z i.val := by
    simp only [polarity, Bool.false_eq_true, ↓reduceIte]
    omega
  rw [h]

theorem absolute_eq {z x : ℕ} (hz : okRow z) (hx : okQuery x) :
    absolute z x = ∑ i : Fin 2496, |signedRow z i.val| * vec x i.val := by
  unfold absolute
  rw [bilinear_eq hz hx, bilinear_eq hz hx,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←add_mul]
  have h : polarity true (signedRow z i.val) + polarity false (signedRow z i.val) =
      |signedRow z i.val| := by
    simp only [polarity, Bool.false_eq_true, ↓reduceIte, abs_eq_max_neg]
    omega
  rw [h]

def ray (z t p m : ℕ) : ℤ × ℤ × ℤ :=
  (signed z t, absolute z p+absolute z m, signed z p-signed z m)

theorem ray_eq {z t p m : ℕ} (hz : okRow z) (ht : okQuery t)
    (hp : okQuery p) (hm : okQuery m) :
    ray z t p m =
    ((∑ i : Fin 2496, signedRow z i.val*vec t i.val),
     (∑ i : Fin 2496, |signedRow z i.val| *(vec p i.val+vec m i.val)),
     (∑ i : Fin 2496, signedRow z i.val*(vec p i.val-vec m i.val))) := by
  unfold ray
  rw [signed_eq hz ht, absolute_eq hz hp,absolute_eq hz hm,
      signed_eq hz hp, signed_eq hz hm]
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]

#print axioms ray_eq

end Response.SATSign.Middle.NorthFinite.Pack.Batch

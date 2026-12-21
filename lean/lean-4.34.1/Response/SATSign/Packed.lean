module

public import Response.SATSign.Interval
@[expose] public section

/-! Balanced radix used by the orbit verifier's integer matrix product.
A packed object is only a speed optimization; decode recovers the
literal signed coefficients, including negative ones. -/
namespace Response.SATSign

def pack (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::xs => a+B*pack B xs

def digit (H x : ℤ) : ℤ := (x+H) % (2*H) - H

def rest (H x : ℤ) : ℤ := (x-digit H x)/(2*H)

def unpack (H : ℤ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n+1, x => digit H x :: unpack H n (rest H x)

theorem digit_pack {H a : ℤ} {xs : List ℤ} (ha : -H ≤ a) (ha' : a < H) :
    digit H (pack (2*H) (a::xs)) = a := by
  have hm : (a+H) % (2*H) = a+H := Int.emod_eq_of_lt (by omega) (by omega)
  rw [pack,digit,show a+2*H*pack (2*H) xs+H = (a+H)+(2*H)*pack (2*H) xs by ring,
    Int.add_emod,Int.mul_emod_right,hm,add_zero,hm]
  ring

theorem rest_pack {H a : ℤ} {xs : List ℤ} (hH : 0 < H) (ha : -H ≤ a) (ha' : a < H) :
    rest H (pack (2*H) (a::xs)) = pack (2*H) xs := by
  rw [rest,digit_pack ha ha',pack,show a+2*H*pack (2*H) xs-a = (2*H)*pack (2*H) xs by ring]
  exact Int.mul_ediv_cancel_left _ (by omega)

theorem unpack_pack {H : ℤ} (hH : 0 < H) (xs : List ℤ)
    (h : ∀ a ∈ xs, -H ≤ a ∧ a < H) :
    unpack H xs.length (pack (2*H) xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have hh := h a (by simp)
    rw [List.length_cons,unpack,digit_pack hh.1 hh.2,rest_pack hH hh.1 hh.2,
      ih (fun a ha => h a (by simp [ha]))]

theorem pack_mul (B q : ℤ) (xs : List ℤ) :
    pack B (xs.map (q*·)) = q*pack B xs := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [List.map_cons,pack,ih,pack]
    ring

theorem pack_zip_add (B : ℤ) (xs ys : List ℤ) (h : xs.length = ys.length) :
    pack B (List.zipWith (·+·) xs ys) = pack B xs+pack B ys := by
  induction xs generalizing ys with
  | nil =>
    have hz : ys = [] := List.length_eq_zero_iff.mp h.symm
    simp [pack,hz]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hh : xs.length = ys.length := by simpa only [List.length_cons,Nat.succ.injEq] using h
      rw [List.zipWith_cons_cons,pack,ih ys hh,pack,pack]
      ring

def ceilSqrt (n : ℕ) : ℕ := if n=0 then 0 else Nat.sqrt (n-1)+1

theorem ceilSqrt_sound (n : ℕ) : n ≤ (ceilSqrt n)^2 := by
  unfold ceilSqrt
  split_ifs with h
  · simp [h]
  · have hh := Nat.lt_succ_sqrt (n-1)
    change n-1 < (Nat.sqrt (n-1)+1)*(Nat.sqrt (n-1)+1) at hh
    rw [pow_two]
    omega

theorem orbit_packed_digit_range : 4256*(2:ℤ)^112 < 2^127 := by decide +kernel

end Response.SATSign

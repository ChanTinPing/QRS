module

public import Mathlib.Tactic.Ring
public import Init.Data.Nat.Bitwise.Lemmas
@[expose] public section

/-!
# Parallel unsigned inequalities in one kernel arithmetic comparison

Pack n independent comparisons in base 2^(b+1), leaving one guard bit in
each lane. The theorem is one-way. Only the integer bounds, the equation
for packed upper minus lower, and the all-guard-bits-set test are trusted.
-/
namespace Response.SATSign.Tagged.Packing

def pack (b : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^(b+1)*pack b f n+f n

def lane (b n j : Nat) := (n-(j+1))*(b+1)+b

def guards (b n : Nat) := pack b (fun _ => 2^b) n

theorem pack_add (b n : Nat) (f g : Nat → Nat) :
    pack b (fun j => f j + g j) n = pack b f n + pack b g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack,pack,pack,ih];ring

theorem pack_mul (b n u : Nat) (f : Nat → Nat) :
    pack b (fun j => u*f j) n = u*pack b f n := by
  induction n with
  | zero => simp [pack]
  | succ n ih => rw [pack,pack,ih];ring

theorem digit {b n : Nat} {f : Nat → Nat}
    (hf : ∀ j < n, f j < 2^(b+1)) {j : Nat} (hj : j < n) :
    (pack b f n).testBit (lane b n j) = (f j).testBit b := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack,Nat.testBit_two_pow_mul_add _ (hf n (by omega))]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|h
    · simp [lane]
    have he : lane b (n+1) j = lane b n j + (b+1) := by
      unfold lane
      rw [show n+1-(j+1)=n-(j+1)+1 by omega]
      ring
    rw [he,ite_eq_right (by omega),Nat.add_sub_cancel]
    exact ih (fun i hi => hf i (by omega)) h

theorem packed_le {b n : Nat} {f g : Nat → Nat}
    (hf : ∀ j < n, f j < 2^b) (hg : ∀ j < n, g j < 2^b)
    (h : ((guards b n + pack b f n - pack b g n) &&& guards b n) = guards b n) :
    ∀ j < n, g j ≤ f j := by
  let d := fun j => 2^b + f j - g j
  have hd : pack b d n + pack b g n = guards b n + pack b f n := by
    unfold guards
    rw [← pack_add,← pack_add]
    clear h hf
    induction n with
    | zero => rfl
    | succ n ih =>
      have h₁ : d n + g n = 2^b + f n :=
        Nat.sub_add_cancel (by have := hg n (by omega);omega)
      rw [pack,pack,h₁,ih (fun i hi => hg i (by omega))]
  rw [← hd,Nat.add_sub_cancel] at h
  intro j hj
  have hmask : (guards b n).testBit (lane b n j) = true := by
    unfold guards
    rw [digit (fun _ _ => by rw [Nat.pow_succ];have := Nat.two_pow_pos b;omega) hj]
    simp
  have hb := congrArg (fun t : Nat => t.testBit (lane b n j)) h
  rw [Nat.testBit_and,hmask,Bool.and_true] at hb
  have hbd : ∀ i < n, d i < 2^(b+1) := by
    intro i hi
    rw [Nat.pow_succ]
    unfold d
    have := hf i hi
    omega
  rw [digit hbd hj] at hb
  by_contra hne
  have : d j < 2^b := by
    unfold d
    have := Nat.two_pow_pos b
    omega
  rw [Nat.testBit_lt_two_pow this] at hb
  contradiction

#print axioms packed_le
end Response.SATSign.Tagged.Packing

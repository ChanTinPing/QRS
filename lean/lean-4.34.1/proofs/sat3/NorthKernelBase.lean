module

public import NorthButterfly
public import NorthProduction
public import Mathlib.Data.Nat.Choose.Basic
@[expose] public section
open Response.SATSign.Middle.NorthFinite.Pack
open Response.SATSign.Middle.NorthFinite.Pack.Batch
namespace NorthCert.Kernel
open Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option exponentiation.threshold 2400

def bin (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

theorem bin_eq (n k : ℕ) : bin n k = n.choose k := by
  unfold bin
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def series (c : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let p := series c n
    let v := c n
    (p.1 + (v <<< (640*n)),p.2 + v)

theorem series_eq (c : ℕ → ℕ) (n : ℕ) :
    series c n = (∑ i ∈ range n, c i * ((2:ℕ)^640)^i, ∑ i ∈ range n, c i) := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    simp only [series,ih,Nat.shiftLeft_eq,pow_mul,sum_range_succ]

def coeff (d s r : ℕ) : ℕ × ℕ :=
  series (fun k => bin (s+d) (k+d) * bin r k) (s+1)

theorem coeff_eq (d s r : ℕ) :
    coeff d s r = (forward (2^640) (fun i : Fin (s+1) =>
      (s+d).choose (i.val+d) * r.choose i.val),
      ∑ i : Fin (s+1), (s+d).choose (i.val+d) * r.choose i.val) := by
  simp only [coeff,series_eq,bin_eq,forward,← Fin.sum_univ_eq_sum_range]

def chunk (z r : ℕ) := (z >>> (64*(26*r))) % 2^(64*26)

def target (z r l : ℕ) : ℤ := signedVal ((chunk z r >>> (64*l)) % 2^64)

theorem target_eq (z r l : ℕ) (h : l < 26) :
    target z r l = signedRow z (26*r+l) := by
  have hh := Sym.extract (z >>> (64*(26*r))) 0 l 26 h
  rw [Nat.zero_shiftLeft,add_zero,Sym.pick_lower,add_comm l] at hh
  unfold target signedRow chunk
  rw [←hh,pick,←binary_read_eq_digit]
  rfl

def below (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && below f n

theorem below_iff {f : ℕ → Bool} {n : ℕ} :
    below f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [below]
  | succ n ih =>
    simp only [below,Bool.and_eq_true,ih]
    exact ⟨fun ⟨a,b⟩ i hi => (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)).elim
      (fun e => e.symm ▸ a) (b i), fun g => ⟨g n (by omega),fun i h => g i (by omega)⟩⟩

def allRows (f : ℕ → ℕ → Bool) (k : ℕ) : List ℕ → Bool
  | [] => true
  | z::zs => f k z && allRows f (k+1) zs

theorem allRows_append {f : ℕ → ℕ → Bool} {xs ys : List ℕ} {k l : ℕ}
    (a : allRows f k xs) (b : allRows f l ys) (h : k+xs.length=l) :
    allRows f k (xs++ys) := by
  induction xs generalizing k with
  | nil => simp only [List.length_nil,Nat.add_zero] at h; exact h.symm ▸ b
  | cons x xs ih =>
    simp only [allRows,Bool.and_eq_true,List.cons_append] at a ⊢
    simp only [List.length_cons] at h
    exact ⟨a.1,ih a.2 (by omega)⟩

theorem allRows_get {f : ℕ → ℕ → Bool} {xs : List ℕ} {k : ℕ} (h : allRows f k xs)
    (i : ℕ) (hi : i<xs.length) : f (k+i) xs[i] := by
  induction xs generalizing k i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [allRows,Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ j =>
      have hh := ih h.2 j (Nat.lt_of_succ_lt_succ hi)
      rw [show k+j.succ=k+1+j by omega,List.getElem_cons_succ]
      exact hh
end NorthCert.Kernel

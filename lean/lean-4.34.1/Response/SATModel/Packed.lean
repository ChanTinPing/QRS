module

public import Response.SATModel.Binary
@[expose] public section

/-!
# Packed moment certificates for any finite positive sampling rule

The sampling law is not required to be normalized, or injectively
indexed. A single check of the total weight prevents every carry.
The sampler may itself be a tensor product; no list of pairs needs to
be materialized to run the kernel computation.
-/
namespace Response.SATModel.Pack
open Finset

structure Batch (α : Type) where
  read : (α → ℕ) → ℕ
  total : (α → ℝ) → ℝ
  add : ∀ (f g : α → ℝ),total (fun i => f i + g i) = total f + total g
  scale : ∀ (f : α → ℝ) (r : ℝ),total (fun i => f i * r) = total f * r
  mono : ∀ {f g : α → ℝ}, (∀ i, f i ≤ g i) → total f ≤ total g
  agree : ∀ (f : α → ℕ),(read f : ℝ) = total (fun i => (f i:ℝ))

namespace Batch
variable {α β : Type} (A : Batch α)

def mass := A.read (fun _ => 1)

theorem constants (r : ℝ) : A.total (fun _ => r) = (A.mass:ℝ)*r := by
  have h := A.scale (fun _ => 1) r
  simpa [mass,A.agree] using h

theorem sum (n : ℕ) (f : ℕ → α → ℝ) :
    A.total (fun i => ∑ k ∈ range n, f k i) = ∑ k ∈ range n,A.total (f k) := by
  induction n with
  | zero => simp [A.constants]
  | succ n ih => simp only [sum_range_succ,A.add,ih]

theorem mirror (n : ℕ) (f : ℕ → α → ℕ) (b : ℕ → ℕ) :
    A.read (fun i => ∑ k ∈ range n,f k i*b k) = ∑ k ∈ range n,A.read (f k)*b k := by
  apply Nat.cast_injective (R := ℝ)
  simp only [A.agree,Nat.cast_sum,Nat.cast_mul]
  rw [A.sum n (fun k i => (f k i:ℝ)*(b k:ℝ))]
  simp only [A.scale]

def tensor (B : Batch β) : Batch (α × β) where
  read f := A.read fun i => B.read fun j => f (i,j)
  total f := A.total fun i => B.total fun j => f (i,j)
  add f g := by simp only [B.add,A.add]
  scale f r := by simp only [B.scale,A.scale]
  mono h := A.mono (fun i => B.mono (fun j => h (i,j)))
  agree f := by simp only [A.agree,B.agree]

theorem tensor_mass (B : Batch β) : (A.tensor B).mass = A.mass*B.mass := by
  apply Nat.cast_injective (R := ℝ)
  change (A.read (fun _ => B.mass) : ℝ) = _
  rw [A.agree,A.constants,Nat.cast_mul]

def sumNat (w : α → ℕ) (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: l => w a * f a + sumNat w f l

noncomputable def sumReal (w : α → ℕ) (f : α → ℝ) : List α → ℝ
  | [] => 0
  | a :: l => (w a:ℝ) * f a + sumReal w f l

noncomputable def rows (l : List α) (w : α → ℕ) : Batch α where
  read f := sumNat w f l
  total f := sumReal w f l
  add f g := by
    induction l with
    | nil => simp [sumReal]
    | cons a l ih => rw [sumReal,ih,sumReal,sumReal];ring
  scale f r := by
    induction l with
    | nil => simp [sumReal]
    | cons a l ih => rw [sumReal,ih,sumReal];ring
  mono {f g} h := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih => exact add_le_add (mul_le_mul_of_nonneg_left (h a) (Nat.cast_nonneg _)) ih
  agree f := by
    induction l with
    | nil => simp [sumReal,sumNat]
    | cons a l ih => rw [sumNat,Nat.cast_add,Nat.cast_mul,ih,sumReal]

end Batch

def digit (B h k : ℕ) := h / B^k % B

theorem digit_eq {B n k : ℕ} {f : ℕ → ℕ} (hb : 0 < B)
    (hf : ∀ j < n, f j < B) (hk : k < n) :
    digit B (∑ j ∈ range n,f j*B^j) k = f k := by
  induction n generalizing f k with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ',show (∑ j ∈ range n,f (j+1)*B^(j+1)) =
      (∑ j ∈ range n,f (j+1)*B^j)*B by simp only [sum_mul,pow_succ,mul_assoc],
      pow_zero,mul_one,add_comm]
    cases k with
    | zero =>
      simp [digit,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ k =>
      rw [digit,pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ hb,
        Nat.div_eq_of_lt (hf 0 (by omega)),zero_add]
      exact ih (f := fun i => f (i+1)) (fun i h => hf _ (by omega)) (by omega)

namespace Batch
variable {α : Type} (A : Batch α) {B q d k : ℕ} {u : α → ℕ} {x : α → ℝ}

def packed (q B d : ℕ) (u : α → ℕ) := A.read fun i => deck q B (u i) d

theorem digit_read (hq : 0 < q) (hb : A.mass * q^d < B)
    (hu : ∀ i, Below (x i) ((u i:ℝ)/q) (1/(q:ℝ))) (hk : k < 2^d) :
    digit B (A.packed q B d u) k = A.read (fun i => draw q (u i) d k) := by
  let f (j : ℕ) (i : α) := draw q (u i) d j
  have hf (j : ℕ) (hj : j < 2^d) : A.read (f j) < B := by
    apply lt_of_le_of_lt _ hb
    apply (Nat.cast_le (α := ℝ)).mp
    rw [A.agree,Nat.cast_mul,←A.constants]
    apply A.mono
    intro i
    have h := (hu i).draw hq d j hj
    have hp : (0:ℝ) < q := by exact_mod_cast hq
    have h₁ := (div_le_iff₀ (pow_pos hp _)).mp (h.under.trans h.up)
    rw [one_mul] at h₁
    exact h₁.trans (by exact_mod_cast Nat.pow_le_pow_right hq (digits_le d j))
  unfold packed
  simp only [deck_eq]
  rw [A.mirror _ f (fun j => B^j)]
  exact digit_eq (lt_of_le_of_lt (Nat.zero_le _) hb) hf hk

theorem estimate (hq : 0 < q) (hb : A.mass * q^d < B)
    (hu : ∀ i, Below (x i) ((u i:ℝ)/q) (1/(q:ℝ))) (hk : k < 2^d) :
    let z := (digit B (A.packed q B d u) k:ℝ) / (q:ℝ)^digits d k
    z ≤ A.total (fun i => x i ^ k) ∧
      A.total (fun i => x i ^ k) ≤ z + (A.mass:ℝ)*(2*(k:ℝ)/q) := by
  rw [A.digit_read hq hb hu hk]
  simp only [A.agree,div_eq_mul_inv,←A.scale]
  constructor
  · exact A.mono (fun i => by simpa only [div_eq_mul_inv] using ((hu i).draw hq d k hk).under)
  have h := A.mono (fun i => sub_le_iff_le_add'.mp ((hu i).draw hq d k hk).cost)
  rw [A.add,A.constants] at h
  simpa only [div_eq_mul_inv,A.scale] using h

#print axioms estimate
end Batch
end Response.SATModel.Pack

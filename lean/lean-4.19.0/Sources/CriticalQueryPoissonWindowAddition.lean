module

public import CriticalQueryPoissonHellinger
public import CriticalQuerySparsePoissonization
public import CriticalQueryHellingerProjection
public import Mathlib.Data.Nat.Choose.Sum
@[expose] public section

/-!
# Exact Poisson addition at every finite output atom
This proves the normal Poisson superposition identity directly for the mass
used in the marked exploration reference, prior to any overflow projection.
-/
namespace JSP960.CriticalQuery.Poisson
open Finset
noncomputable section

theorem mass_convolution (a b : ℝ) (k : ℕ) :
    ∑ i ∈ range (k+1), mass a i * mass b (k-i) = mass (a+b) k := by
  unfold mass
  rw [neg_add,Real.exp_add]
  have he (i : ℕ) (hi : i ∈ range (k+1)) :
      Real.exp (-a) * a ^ i / (i.factorial : ℝ) *
        (Real.exp (-b) * b ^ (k-i) / ((k-i).factorial : ℝ)) =
      (Real.exp (-a) * Real.exp (-b)) *
        ((a ^ i * b ^ (k-i) * (k.choose i : ℝ)) / (k.factorial : ℝ)) := by
    have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    have hc : ((k.choose i : ℝ) * (i.factorial : ℝ) * ((k-i).factorial : ℝ)) =
        (k.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have hF1 : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have hF2 : ((k-i).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k-i)
    have hF3 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    field_simp [hF1,hF2,hF3]
    rw [← hc]
    ring
  rw [sum_congr rfl he, ← mul_sum, ← sum_div, ← add_pow, mul_div_assoc]

#print axioms mass_convolution
end
end JSP960.CriticalQuery.Poisson


namespace JSP960.CriticalQuery.Poissonization
open Finset Predictable
noncomputable section

/-- The overflow atom means the count is already at least n. Once the sum
overflows it remains overflowed. -/
def addWindow {n : ℕ} : Option (Fin n) × Option (Fin n) → Option (Fin n)
  | (.some i,.some j) => if h : i.val+j.val<n then some ⟨i.val+j.val,h⟩ else none
  | _ => none

theorem addWindow_some_iff (n : ℕ) (i j k : Fin n) :
    addWindow (some i,some j) = some k ↔ i.val+j.val=k.val := by
  change (if h : i.val+j.val<n then some (⟨i.val+j.val,h⟩ : Fin n) else none) =
      some k ↔ i.val+j.val=k.val
  by_cases h : i.val+j.val<n
  · rw [dite_eq_left h,Option.some.injEq]
    exact Fin.ext_iff
  · rw [dite_eq_right h]
    constructor
    · intro h'
      cases h'
    · intro h'
      exact (h (h' ▸ k.isLt)).elim

theorem window_sum_small (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (k : Fin n) :
    (mapLaw (join (window a ha n) (fun _ => window b hb n)) addWindow).mass (some k) =
      (window (a+b) (add_nonneg ha hb) n).mass (some k) := by
  classical
  have hn : (none : Option (Fin n)) ≠ some k := by intro hh; cases hh
  simp only [mapLaw,pushMass,join,window,Fintype.sum_prod_type,Fintype.sum_option,addWindow,
    hn,ite_false,sum_const_zero,zero_add]
  have hI : (∑ i : Fin n, ∑ j : Fin n,
    if (if h : i.val+j.val<n then some (⟨i.val+j.val,h⟩ : Fin n) else none) = some k
      then Poisson.mass a i.val * Poisson.mass b j.val else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i.val+j.val=k.val then
        Poisson.mass a i.val * Poisson.mass b j.val else 0 := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    have h := addWindow_some_iff n i j k
    simp only [addWindow] at h
    simp only [h]
  have hp := Fintype.sum_prod_type (fun z : Fin n × Fin n =>
    if z.1.val+z.2.val=k.val then Poisson.mass a z.1.val*Poisson.mass b z.2.val else 0)
  refine hI.trans ?_
  rw [← hp, ← sum_filter, ← Poisson.mass_convolution]
  refine sum_bij (fun (z : Fin n × Fin n) _ => z.1.val) ?_ ?_ ?_ ?_
  · intro z hz
    have h := (mem_filter.mp hz).2
    simp only [mem_range]
    omega
  · intro z hz w hw he
    have hz' := (mem_filter.mp hz).2
    have hw' := (mem_filter.mp hw).2

    exact Prod.ext (Fin.ext he) (Fin.ext (by omega))
  · intro i hi
    have hir := mem_range.mp hi
    have hik : i ≤ k.val := by omega
    let z : Fin n × Fin n := (⟨i, by omega⟩,⟨k.val-i, by omega⟩)
    exact ⟨z,mem_filter.mpr ⟨mem_univ _, by dsimp [z]; omega⟩,rfl⟩
  · intro z hz
    have hh := (mem_filter.mp hz).2
    rw [show k.val-z.1.val = z.2.val by omega]

/-- Saturated addition of two finite Poisson windows is exactly the finite
window of the sum rate. This proves aggregation of independent sparse
sites without approximating or re-normalizing the overflow probability. -/
theorem window_add_law (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    mapLaw (join (window a ha n) (fun _ => window b hb n)) addWindow =
      window (a+b) (add_nonneg ha hb) n := by
  let P := mapLaw (join (window a ha n) (fun _ => window b hb n)) addWindow
  let Q := window (a+b) (add_nonneg ha hb) n
  have hext {p q : FiniteLaw (Option (Fin n))} (h : p.mass = q.mass) :
      p = q := by cases p; cases q; cases h; rfl
  apply hext
  funext w
  cases w with
  | some k => exact window_sum_small a b ha hb n k
  | none =>
    have hp := P.total
    have hq := Q.total
    rw [Fintype.sum_option] at hp hq
    have hc (k : Fin n) : P.mass (some k) = Q.mass (some k) :=
      window_sum_small a b ha hb n k
    simp only [hc] at hp
    change P.mass none = Q.mass none
    linarith

#print axioms window_add_law
end
end JSP960.CriticalQuery.Poissonization


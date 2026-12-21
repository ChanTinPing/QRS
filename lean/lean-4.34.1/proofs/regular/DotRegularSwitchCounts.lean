module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Tactic.Linarith
@[expose] public section

/-! A finite switching estimate for an unweighted uniform ensemble.
A bounded defect mean and many forward/few reverse repairs imply
a uniform positive probability of zero defects. -/
open Finset
namespace Response.Regular.DotOuter

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

def defectLayer (D : Ω → ℕ) (k : ℕ) : Finset Ω :=
  univ.filter fun x => D x = k

def defectAtMost (D : Ω → ℕ) (k : ℕ) : Finset Ω :=
  univ.filter fun x => D x ≤ k

omit [DecidableEq Ω] in
theorem defectLayer_bound (D : Ω → ℕ) (R : Ω → Ω → Prop) [∀ x y, Decidable (R x y)]
    {k L C : ℕ} (hL : 0 < L)
    (down : ∀ {x y}, R x y → D y < D x)
    (out : ∀ x, D x = k+1 → L ≤ #(univ.filter (R x)))
    (into : ∀ y, D y ≤ k → #(univ.filter (fun x => R x y)) ≤ L*C) :
    #(defectLayer D (k+1)) ≤ #(defectAtMost D k)*C := by
  have h := card_mul_le_card_mul (s:=defectLayer D (k+1)) (t:=defectAtMost D k)
    (m:=L) (n:=L*C) R (fun x hx => ?_) (fun y hy => ?_)
  · apply Nat.le_of_mul_le_mul_right _ hL
    simpa only [mul_comm L C,← mul_assoc] using h
  · have e : D x = k+1 := (mem_filter.mp hx).2
    refine (out x e).trans (card_le_card ?_)
    intro y hy
    rw [mem_bipartiteAbove]
    have r := (mem_filter.mp hy).2
    exact ⟨mem_filter.mpr ⟨mem_univ _,by have := down r; omega⟩,r⟩
  · have e : D y ≤ k := (mem_filter.mp hy).2
    exact (card_le_card (fun x hx => by
      rw [mem_bipartiteBelow] at hx
      exact mem_filter.mpr ⟨mem_univ _,hx.2⟩)).trans
      (into y e)

theorem defectAtMost_bound (D : Ω → ℕ) {K C : ℕ}
    (h : ∀ k < K, #(defectLayer D (k+1)) ≤ #(defectAtMost D k)*C) :
    #(defectAtMost D K) ≤ (C+1)^K * #(defectLayer D 0) := by
  induction K with
  | zero =>
    simp only [pow_zero,one_mul]
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,Nat.le_zero.mp (mem_filter.mp hx).2⟩
  | succ K ih =>
    have a := ih (fun k hk => h k (by omega))
    have b := h K (by omega)
    calc
      #(defectAtMost D (K+1)) ≤ #(defectAtMost D K ∪ defectLayer D (K+1)) := by
        apply card_le_card
        intro x hx
        have e := (mem_filter.mp hx).2
        rw [mem_union]
        by_cases xx : D x ≤ K
        · exact Or.inl (mem_filter.mpr ⟨mem_univ _,xx⟩)
        · exact Or.inr (mem_filter.mpr ⟨mem_univ _,by omega⟩)
      _ ≤ #(defectAtMost D K) + #(defectLayer D (K+1)) := card_union_le _ _
      _ ≤ #(defectAtMost D K) + #(defectAtMost D K)*C :=
        Nat.add_le_add_left b _
      _ ≤ (C+1)^(K+1) * #(defectLayer D 0) := by
        rw [pow_succ]
        nlinarith only [Nat.mul_le_mul_right (C+1) a]

theorem defectZero_positive_fraction (D : Ω → ℕ) (R : Ω → Ω → Prop)
    [∀ x y, Decidable (R x y)]
    {K L C μ : ℕ} (hL : 0 < L) (threshold : 2*μ ≤ K+1)
    (mean : ∑ x, D x ≤ μ * Fintype.card Ω)
    (down : ∀ {x y}, R x y → D y < D x)
    (out : ∀ x, 0 < D x → D x ≤ K → L ≤ #(univ.filter (R x)))
    (into : ∀ y, D y < K → #(univ.filter (fun x => R x y)) ≤ L*C) :
    Fintype.card Ω ≤ (2*(C+1)^K) * #(defectLayer D 0) := by
  have layer_bound : ∀ k < K, #(defectLayer D (k+1)) ≤ #(defectAtMost D k)*C := by
    intro k hk
    exact defectLayer_bound D R (k:=k) hL down (fun x hx => out x (by omega) (by omega))
      (fun y hy => into y (by omega))
  have cum := defectAtMost_bound D layer_bound
  let bad : Finset Ω := univ.filter fun x => ¬ D x ≤ K
  have sumlb : #bad * (K+1) ≤ ∑ x ∈ bad, D x := by
    simpa using (sum_le_sum (s:=bad) (f:=fun _ => K+1) (g:=D) (fun x hx => by
      have n := (mem_filter.mp hx).2
      omega))
  have sumle : ∑ x ∈ bad, D x ≤ ∑ x, D x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have half : 2*#bad ≤ Fintype.card Ω := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos K)
    nlinarith only [sumlb.trans (sumle.trans mean),
      Nat.mul_le_mul_right (Fintype.card Ω) threshold]
  have split : Fintype.card Ω = #(defectAtMost D K)+#bad := by
    unfold defectAtMost bad
    simpa using (card_filter_add_card_filter_not (s:=univ) (p:=fun x : Ω => D x ≤ K)).symm
  nlinarith only [split,half,Nat.mul_le_mul_left 2 cum]

#print axioms defectZero_positive_fraction
end Response.Regular.DotOuter

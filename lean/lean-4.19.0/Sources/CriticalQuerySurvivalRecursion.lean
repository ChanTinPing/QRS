module

public import CriticalQueryIndependentFields
public import CriticalQueryPerronSmoothing
public import Mathlib.Algebra.Order.Field.GeomSum
@[expose] public section

/-!
# Survival to R generations for the slightly supercritical upper forest
We need only up to order R generations (not infinite survival). Split
neighbors into two independent blocks of nonnegligible Perron weight.
This gives a strictly negative quadratic term even if the one-step
mean is as large as 1+C/R. The true narrow-layer stopping argument may
then be run without changing to a subcritical residual-sample measure.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem one_add_sum_le_prod (F : Finset V) (t : V→ℝ) (h : ∀ x∈F,0≤t x) :
    1+(∑ x∈F,t x) ≤ ∏ x∈F,(1+t x) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert x F hx ih =>
    rw [sum_insert hx,prod_insert hx]
    have hh := ih (fun y hy => h y (mem_insert_of_mem hy))
    have hA := h x (mem_insert_self _ _)
    have hS : 0≤∑ y∈F,t y := sum_nonneg (fun y hy => h y (mem_insert_of_mem hy))
    have hpre := mul_le_mul_of_nonneg_left hh (show 0≤1+t x by linarith)
    nlinarith [mul_nonneg hA hS]

def aliveParent (F : Finset V) (t : V→ℝ) : ℝ := 1-∏ x∈F,(1-t x)

theorem aliveParentBounds (F : Finset V) (t : V→ℝ) (h : ∀ x∈F,0≤t x ∧ t x≤1) :
    let S := ∑ x∈F,t x
    S/(1+S) ≤ aliveParent F t ∧ aliveParent F t ≤ S := by
  dsimp only
  let S := ∑ x∈F,t x
  have hS : 0≤S := sum_nonneg (fun x hx => (h x hx).1)
  have h0 : 0<1+S := by linarith
  have hP : 0≤∏ x∈F,(1-t x) := prod_nonneg (fun x hx => sub_nonneg.mpr (h x hx).2)
  have hh : (∏ x∈F,(1-t x))*(1+S) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (one_add_sum_le_prod F t (fun x hx => (h x hx).1)) hP).trans
    rw [← prod_mul_distrib]
    exact prod_le_one₀ (fun x hx => mul_nonneg (sub_nonneg.mpr (h x hx).2) (by linarith [(h x hx).1]))
      (fun x _ => by nlinarith [sq_nonneg (t x)])
  refine ⟨?_,?_⟩
  · unfold aliveParent
    apply (div_le_iff₀ h0).mpr
    change S ≤ (1-∏ x∈F,(1-t x))*(1+S)
    nlinarith
  · unfold aliveParent
    exact (one_sub_prod_le F (fun x => 1-t x) (fun x hx => by
      obtain ⟨h0,h1⟩ := h x hx
      exact ⟨sub_nonneg.mpr h1,sub_le_self _ h0⟩)).trans_eq
        (sum_congr rfl (fun x _ => by ring))

/-- The bad sign in survival propagation comes from two disjoint sibling
blocks. No product combines two copies of the same private clock. -/
theorem aliveParent_quadratic (A B : Finset V) (hAB : Disjoint A B) (t : V→ℝ)
    (a κ C : ℝ) (ha : 0≤a) (hκ : 0≤κ) (hC : 0≤C)
    (ht : ∀ x∈A∪B, 0≤t x ∧ t x≤1)
    (hA : κ*a≤∑ x∈A,t x) (hB : κ*a≤∑ x∈B,t x)
    (hA' : (∑ x∈A,t x)≤C) (hB' : (∑ x∈B,t x)≤C) :
    aliveParent (A∪B) t ≤ (∑ x∈A∪B,t x)-(κ/(1+C))^2*a^2 := by
  have hhA := aliveParentBounds A t (fun x hx => ht x (mem_union_left _ hx))
  have hhB := aliveParentBounds B t (fun x hx => ht x (mem_union_right _ hx))
  dsimp only at hhA hhB
  let S := ∑ x∈A,t x
  let T := ∑ x∈B,t x
  let U := aliveParent A t
  let W := aliveParent B t
  let e := κ*a/(1+C)
  have hS : 0≤S := (mul_nonneg hκ ha).trans hA
  have hT : 0≤T := (mul_nonneg hκ ha).trans hB
  have hC' : 0<1+C := by linarith
  have hS' : 0<1+S := by linarith
  have hT' : 0<1+T := by linarith
  have hU : e≤U := by
    apply le_trans _ hhA.1
    dsimp [e]
    have hb := div_le_div_of_nonneg_left (mul_nonneg hκ ha) hS' (show 1+S≤1+C by linarith)
    exact hb.trans ((div_le_div_iff_of_pos_right hS').mpr hA)
  have hW : e≤W := by
    apply le_trans _ hhB.1
    dsimp [e]
    have hb := div_le_div_of_nonneg_left (mul_nonneg hκ ha) hT' (show 1+T≤1+C by linarith)
    exact hb.trans ((div_le_div_iff_of_pos_right hT').mpr hB)
  have hQ : e^2≤U*W := by
    rw [sq]
    exact mul_le_mul hU hW (by dsimp [e]; positivity) ((by dsimp [e]; positivity : 0≤e).trans hU)
  have heq : aliveParent (A∪B) t = U+W-U*W := by
    simp only [U,W,aliveParent,prod_union hAB]
    ring
  rw [heq,sum_union hAB]
  have hcal : (κ/(1+C))^2*a^2 = e^2 := by dsimp [e]; ring
  rw [hcal]
  change _ ≤ S+T-_
  linarith [hhA.2,hhB.2]

omit [DecidableEq V] in
theorem reciprocal_survival_recursion (ν c : ℝ) (a : ℕ→ℝ)
    (hν : 1≤ν) (hc : 0<c) (ha : ∀ k, 0≤a k)
    (hrec : ∀ k, a (k+1)≤ν*a k-c*(a k)^2) (n : ℕ) (hn : 0<n) :
    a n ≤ ν^(n+1)/(c*n) := by
  classical
  let b : ℕ→ℝ := fun k => a k/ν^k
  let γ := c/ν
  have hν0 : 0<ν := by linarith
  have hγ : 0<γ := div_pos hc hν0
  have hb (k : ℕ) : 0≤b k := div_nonneg (ha k) (pow_nonneg hν0.le _)
  have hpos (k : ℕ) : 0<ν^k := pow_pos hν0 _
  have hrecb (k : ℕ) : b (k+1)≤b k-γ*(b k)^2 := by
    apply (div_le_iff₀ (hpos (k+1))).mpr
    have h := hrec k
    have hpow : 1≤ν^k := one_le_pow₀ hν
    have he : (b k-γ*(b k)^2)*ν^(k+1) =
        ν*a k-c*(a k)^2/ν^k := by
      dsimp [b,γ]
      simp only [pow_succ]
      field_simp [(hpos k).ne',hν0.ne']

    rw [he]
    have hd : c*(a k)^2/ν^k≤c*(a k)^2 := (div_le_iff₀ (hpos k)).mpr
      (le_mul_of_one_le_right (by positivity) hpow)
    linarith
  have hinv (k : ℕ) : b k=0 ∨ γ*(k:ℝ)≤(b k)⁻¹ := by
    induction k with
    | zero => exact Or.inr (by simpa only [Nat.cast_zero,mul_zero] using inv_nonneg.mpr (hb 0))
    | succ k ih =>
      by_cases hz : b (k+1)=0
      · exact Or.inl hz
      · have hk : 0<b (k+1) := lt_of_le_of_ne (hb _) (fun he => hz he.symm)
        have hk0 : 0<b k := by
          have hh := hrecb k
          nlinarith [mul_nonneg hγ.le (sq_nonneg (b k))]
        have hdiff : γ≤(b (k+1))⁻¹-(b k)⁻¹ := by
          have he : (b (k+1))⁻¹-(b k)⁻¹ =
              (b k-b (k+1))/(b (k+1)*b k) := by field_simp [hk.ne',hk0.ne']
          rw [he]
          apply (le_div_iff₀ (mul_pos hk hk0)).mpr
          have hdec : b (k+1)≤b k := by
            nlinarith [hrecb k,mul_nonneg hγ.le (sq_nonneg (b k))]
          have hp := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdec hk0.le) hγ.le
          nlinarith [hrecb k]
        have hih := ih.resolve_left hk0.ne'
        right
        push_cast
        linarith
  rcases hinv n with hz | hz
  · have he : a n=0 := by
      have H : a n/ν^n=0 := hz
      exact (div_eq_zero_iff.mp H).resolve_right (hpos n).ne'
    rw [he]
    positivity
  · have hR : 0<(n:ℝ) := by exact_mod_cast hn
    have hB : 0<b n := by
      by_contra! hN0
      have H := le_antisymm hN0 (hb n)
      rw [H,inv_zero] at hz
      exact (not_le_of_gt (mul_pos hγ hR)) hz
    have h := (le_div_iff₀ hB).mp (show γ*(n:ℝ)≤1/b n by simpa only [one_div] using hz)
    apply (le_div_iff₀ (mul_pos hc hR)).mpr
    have he : (γ*(n:ℝ))*b n = a n*(c*n)/(ν^(n+1)) := by
      dsimp [γ,b]
      rw [pow_succ]
      ring
    rw [he] at h
    exact (div_le_iff₀ (hpos (n+1))).mp h |>.trans_eq (one_mul _)

#print axioms aliveParent_quadratic
#print axioms reciprocal_survival_recursion
end
end JSP960.CriticalQuery.FixedSample

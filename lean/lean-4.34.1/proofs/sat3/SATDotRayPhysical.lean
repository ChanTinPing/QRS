module

public import SATDotRayBalance
public import SATDotRayBox
@[expose] public section

/-! Evaluate the two signed branches in the *same* basis as the integer
certificate. Pair reversal removes the square roots and permits one
comparison per unordered pair. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom
open Finset

variable {I : Type} [Fintype I]

def branch (w u v c : I → ℝ) (s t r l : ℕ) : ℝ :=
  ∑ a, w a * coeff (inner (v a)) (u a) (v a) (c a) (s+2) (r+2) *
    coeff (bin (v a)) (u a) (v a) (c a) t l

theorem branch_swap (w u v c : I → ℝ) (σ : I ≃ I)
    (hw : ∀ a, w (σ a) = w a) (hu : ∀ a, u (σ a) = v a)
    (hv : ∀ a, v (σ a) = u a) (hc : ∀ a, c (σ a) = c a)
    (s t r l : ℕ) :
    branch w u v c s t r l / weight s = branch w u v c r l s t / weight r := by
  simp only [branch,div_eq_mul_inv,sum_mul]
  refine Fintype.sum_equiv σ _ _ ?_
  intro a
  rw [hw,hu,hv,hc,outer_reciprocity (u a) (v a) (c a)]
  have h := inner_reciprocity (u a) (v a) (c a) s r
  simp only [div_eq_mul_inv] at h
  linear_combination (w a * coeff (bin (u a)) (v a) (u a) (c a) l t) * h

def both (w u v : I → ℝ) (s t r l : ℕ) : ℝ :=
  branch w u v (fun a => 1-u a-v a) s t r l +
  branch w v v (fun a => -v a) s t r l

def moments (w u v : I → ℝ) (i j k : ℕ) : ℝ :=
  moment w u v (fun a => (1-u a)*(1-v a)) i j k + minus w v (i+j+k) k

theorem both_read (w u v : I → ℝ) (s t r l : ℕ) :
    both w u v s t r l = kernelRead (moments w u v) s t r l := by
  unfold both branch
  rw [aggregate w u v (fun a => 1-u a-v a)
        (fun a => inner_series _ _ _) (fun a => outer_series _ _ _),
      aggregate w v v (fun a => -v a)
        (fun a => inner_series _ _ _) (fun a => outer_series _ _ _)]
  rw [show (fun a => 1-u a-v a+u a*v a) = (fun a => (1-u a)*(1-v a)) from
      funext fun _ => by ring]
  simp only [kernelRead,moments,negative_read,mul_add,sum_add_distrib]
  
theorem both_swap (w u v : I → ℝ) (σ : I ≃ I)
    (hw : ∀ a, w (σ a) = w a) (hu : ∀ a, u (σ a) = v a)
    (hv : ∀ a, v (σ a) = u a) (s t r l : ℕ) :
    both w u v s t r l / weight s = both w u v r l s t / weight r := by
  simp only [both,add_div]
  rw [branch_swap w u v (fun a => 1-u a-v a) σ hw hu hv
        (fun a => by rw [hu,hv]; ring) s t r l,
      branch_swap w v v (fun a => -v a) (Equiv.refl _) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) s t r l]

def scaleEta : ℝ := 640018*132289363 / 10^14

def envelope (w u v : I → ℝ) (cut : RayIndex → ℝ) (i j : RayIndex) : ℝ :=
  scaleEta*(both w u v (rayS i) (rayT i) (rayS j) (rayT j) +
    if i=j then cut i+0.00030 else 0) / weight (rayS i)

theorem envelope_symm (w u v : I → ℝ) (σ : I ≃ I)
    (hw : ∀ a, w (σ a) = w a) (hu : ∀ a, u (σ a) = v a)
    (hv : ∀ a, v (σ a) = u a) (cut : RayIndex → ℝ) (i j : RayIndex) :
    envelope w u v cut i j = envelope w u v cut j i := by
  by_cases h : i=j
  · rw [h]
  simp only [envelope,ite_eq_right h,ite_eq_right (Ne.symm h),add_zero,mul_div_assoc]
  rw [both_swap w u v σ hw hu hv]

theorem envelope_upper (w u v : I → ℝ) (σ : I ≃ I)
    (hw : ∀ a, w (σ a) = w a) (hu : ∀ a, u (σ a) = v a)
    (hv : ∀ a, v (σ a) = u a) (cut : RayIndex → ℝ)
    {A : RayIndex → RayIndex → ℤ} (hs : ∀ i j, A i j = A j i)
    (ho : ∀ i j, j < i → scaleEta *
       kernelRead (moments w u v) (rayS i) (rayT i) (rayS j) (rayT j) ≤
       decodeZ rayY (A i j)*weight (rayS i))
    (hd : ∀ i, scaleEta * (kernelRead (moments w u v) (rayS i) (rayT i) (rayS i) (rayT i)
         + (cut i+0.00030)) ≤ decodeZ rayY (A i i)*weight (rayS i)) :
    ∀ i j, envelope w u v cut i j ≤ decodeZ rayY (A i j) := by
  have hp (i : RayIndex) : 0 < weight (rayS i) := by unfold weight; positivity
  have het (i j : RayIndex) (h : j < i) : envelope w u v cut i j ≤ decodeZ rayY (A i j) := by
    rw [envelope,ite_eq_right (ne_of_gt h),add_zero,both_read,div_le_iff₀ (hp _)]
    exact ho i j h
  intro i j
  rcases lt_trichotomy j i with h|rfl|h
  · exact het i j h
  · rw [envelope,ite_eq_left rfl,both_read,div_le_iff₀ (hp _)]
    exact hd _
  · rw [envelope_symm w u v σ hw hu hv,hs]
    exact het j i h

#print axioms both_read
#print axioms envelope_upper
end Response.SATSign.Middle.NorthFinite.Atom

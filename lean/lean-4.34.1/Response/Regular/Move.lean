module

public import Response.Regular.Clip
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
@[expose] public section

noncomputable section
namespace Response.Regular

variable {C : Type*} [DecidableEq C] {d : ℕ}

def mask (a : Option C × Option C) (j : Bool × Bool) :=
  (if j.1 then none else a.1, if j.2 then none else a.2)

def near (a b : Option C × Option C) : Bool := decide (a.1 = b.1 ∨ a.2 = b.2)

def changes (J : Fin d → Bool × Bool) (f : Bool × Bool → Bool) : ℝ :=
  ∑ i, if f (J i) then (1:ℝ) else 0

def move (a b : Option C × Option C) (J : Fin d → Bool × Bool) : ℝ :=
  (∑ i, ((if mask a (J i) = b then (1:ℝ) else 0) -
    (if a = b then (1:ℝ) else 0))) / d

theorem move_support (a b : Option C × Option C) (J : Fin d → Bool × Bool) :
    (Finset.univ.image (mask a)).card ≤ 4 ∧
      (b ∉ Finset.univ.image (mask a) → move a b J = 0) := by
  constructor
  · exact Finset.card_image_le.trans (by simp [Fintype.card_prod])
  · intro h
    have m (j) : mask a j ≠ b := fun e =>
      h (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩)
    have n : a ≠ b := by simpa [mask] using m (false,false)
    simp [move,m,n]

theorem move_bound (a b : Option C × Option C) (J : Fin d → Bool × Bool)
    (hd : 0 < (d:ℝ)) :
    let X := changes J Prod.fst
    let Y := changes J Prod.snd
    (d:ℝ)^2 * (move a b J)^2 ≤ if near a b then (X+Y)^2 else X*Y := by
  intro X Y
  let F := fun j => ((if mask a j = b then (1:ℝ) else 0) - (if a = b then (1:ℝ) else 0))
  let M := ∑ i, F (J i)
  rw [← mul_pow,show (d:ℝ)*move a b J = M from mul_div_cancel₀ _ hd.ne']
  have nx : 0 ≤ X := Finset.sum_nonneg fun i _ => by split <;> norm_num
  have ny : 0 ≤ Y := Finset.sum_nonneg fun i _ => by split <;> norm_num
  split
  next =>
    have h (j : Bool × Bool) : |F j| ≤
        (if j.1 then (1:ℝ) else 0) + (if j.2 then (1:ℝ) else 0) := by
      rcases j with ⟨x,y⟩
      cases x <;> cases y <;> simp [F,mask] <;> split_ifs <;> norm_num
    have s := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h (J i)
    rw [Finset.sum_add_distrib] at s
    have k : |M| ≤ X+Y := (Finset.abs_sum_le_sum_abs _ _).trans s
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) k 2
  next h =>
    have n : ¬(a.1=b.1 ∨ a.2=b.2) := by simpa [near] using h
    have ne : a ≠ b := fun e => n (Or.inl (congrArg Prod.fst e))
    have z : 0 ≤ M := Finset.sum_nonneg fun i _ => by
      simp [F,ne]
      split <;> norm_num
    have point (j : Bool × Bool) :
        F j ≤ (if j.1 then (1:ℝ) else 0) ∧ F j ≤ (if j.2 then (1:ℝ) else 0) := by
      unfold F
      simp only [ne,↓reduceIte,sub_zero]
      split
      next e =>
        have x := congrArg Prod.fst e
        have y := congrArg Prod.snd e
        have l : j.1 = true := by
          by_contra g
          exact n (Or.inl (by simpa [mask,g] using x))
        have r : j.2 = true := by
          by_contra g
          exact n (Or.inr (by simpa [mask,g] using y))
        simp [l,r]
      next => constructor <;> split <;> norm_num
    rw [sq]
    exact mul_le_mul (Finset.sum_le_sum fun i _ => (point (J i)).1)
      (Finset.sum_le_sum fun i _ => (point (J i)).2) z nx

theorem change_nonneg (J : Fin d → Bool × Bool) (f : Bool × Bool → Bool) :
    0 ≤ changes J f ∧ 0 ≤ changes J f*(changes J f-1) := by
  by_cases e : ∃ i, f (J i) = true
  · obtain ⟨i,h⟩ := e
    have x : 1 ≤ changes J f := by
      have g := Finset.single_le_sum (f:=fun j => if f (J j) then (1:ℝ) else 0)
        (fun j _ => by split <;> norm_num) (Finset.mem_univ i)
      simpa [h,changes] using g
    constructor <;> nlinarith
  · push Not at e
    simp [changes,e]

variable {Ω : Type*} [Fintype Ω]

theorem near_slice (p : Ω → ℝ) (a : Ω → Option C × Option C)
    (b : Option C × Option C) {u : ℝ} (hp : ∀ i, 0 ≤ p i)
    (h₁ : (∑ i, p i * (if (a i).1 = b.1 then 1 else 0)) ≤ u)
    (h₂ : (∑ i, p i * (if (a i).2 = b.2 then 1 else 0)) ≤ u) :
    (∑ i, p i * (if near (a i) b then 1 else 0)) ≤ 2*u := by
  have h := add_le_add h₁ h₂
  rw [← Finset.sum_add_distrib,← two_mul] at h
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hp i)
  simp only [near,decide_eq_true_eq]
  split_ifs <;> first | norm_num1; done | tauto

end Response.Regular

module

public import Response.ER.ProbeLaw
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Probe
variable {X I J : Type} [Fintype X] (μ : Law X)

def iid (I : Type) [Fintype I] [DecidableEq I] : Law (I → X) where
  w a := ∏ i, μ.w (a i)
  nonneg a := prod_nonneg (fun _ _ => μ.nonneg _)
  total := by rw [← Fintype.prod_sum (fun _ : I => μ.w)]; simp [μ.total]

variable [Fintype I] [DecidableEq I]

theorem refresh (i : I) (f : (I → X) → ℝ) :
    avg (iid μ I) f = avg μ (fun x => avg (iid μ I) (fun a => f (Function.update a i x))) := by
  let T (p : X × (I → X)) := (p.2 i,Function.update p.2 i p.1)
  have hi : Function.Involutive T := by
    rintro ⟨x,a⟩
    simp [T]
  have he (a : I → X) (x : X) :
      μ.w (a i) * (iid μ I).w (Function.update a i x) = μ.w x * (iid μ I).w a := by
    simp only [iid]
    rw [← Finset.mul_prod_erase _ _ (mem_univ i),← Finset.mul_prod_erase _ (fun j => μ.w (a j))
      (mem_univ i),Function.update_self]
    have h : (∏ j ∈ univ.erase i, μ.w (Function.update a i x j)) =
        ∏ j ∈ univ.erase i, μ.w (a j) := by
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [h,mul_left_comm]
  let g (p : X × (I → X)) := μ.w p.1 * ((iid μ I).w p.2 * f p.2)
  have h := Equiv.sum_comp (hi.toPerm) g
  have hl : ∑ p, g p = avg (iid μ I) f := by
    rw [Fintype.sum_prod_type]
    simp only [g,← mul_sum,← sum_mul,μ.total,one_mul,avg]
  rw [← hl,← h,Fintype.sum_prod_type]
  simp only [avg,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro a _
  change μ.w (a i) * ((iid μ I).w (Function.update a i x) * _) = _
  rw [← mul_assoc,he,mul_assoc]
  rfl

theorem scale_right (a : ℝ) (f : X → ℝ) : avg μ (fun x => f x * a) = avg μ f * a := by
  simp only [avg,← mul_assoc,← sum_mul]

def splice (T : Finset J) (x y : J → X) [DecidableEq J] (i : J) := if i ∈ T then y i else x i

variable [Fintype J] [DecidableEq J]

theorem fresh (e : J → I) (he : Function.Injective e) (T : Finset J)
    (f : (I → X) → ℝ) (g : (J → X) → ℝ)
    (hf : ∀ j ∈ T, ∀ (a : I → X) x, f (Function.update a (e j) x) = f a) :
    avg (iid μ I) (fun a => f a * g (a ∘ e)) =
    avg (iid μ I) (fun a => f a * avg (iid μ J) (fun b => g (splice T (a ∘ e) b))) := by
  induction T using Finset.induction_on with
  | empty =>
    have h (a b : J → X) : splice ∅ a b = a := by ext; simp [splice]
    simp only [h,avg_const]
  | @insert j T hj ih =>
    rw [ih (fun l hl => hf l (mem_insert_of_mem hl))]
    conv_lhs => rw [refresh μ (e j)]
    conv_rhs =>
      arg 2
      ext a
      arg 2
      rw [refresh μ j]
    conv_lhs => rw [swap]
    apply congrArg (avg _)
    funext a
    simp only [hf j (mem_insert_self _ _),scale]
    congr 1
    apply congrArg (avg _)
    funext x
    apply congrArg (avg _)
    funext b
    congr 1
    funext l
    by_cases hl : l = j
    · subst l; simp [splice,hj]
    · simp [splice,hl,Function.update_of_ne (he.ne hl)]

theorem marginal (e : J → I) (he : Function.Injective e) (g : (J → X) → ℝ) :
    avg (iid μ I) (fun a => g (a ∘ e)) = avg (iid μ J) g := by
  have h (a b : J → X) : splice univ a b = b := by ext; simp [splice]
  simpa only [h,one_mul,avg_const] using
    fresh μ e he univ (fun _ => 1) g (by intros; rfl)
end Response.ER.Probe

module

public import Response.ER.Iid
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Probe
variable {X I J Y : Type} [Fintype X] (μ : Law X)

theorem avg_sum (s : Finset I) (f : X → I → ℝ) :
    avg μ (fun x => ∑ v ∈ s, f x v) = ∑ v ∈ s, avg μ (fun x => f x v) := by
  simp only [avg,mul_sum]; rw [sum_comm]

def pick (j : J → Y) (u : J) := (u,j u)
theorem inj (j : J → Y) : Function.Injective (pick j) := fun _ _ h => congrArg Prod.fst h

variable [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
variable (τ : Law (J → Y)) (g : (J → X) → ℝ)
def deg (a : J × Y → X) (v : J × Y) :=
  avg τ (fun j => if j v.1 = v.2 then g (a ∘ pick j) else 0)

def shared (j l : J → Y) := univ.filter (fun u => j u = l u)

omit [Fintype X] in
theorem squares (a : J × Y → X) :
    ∑ v, deg τ g a v ^ 2 =
      avg τ (fun j => avg τ (fun l =>
        ((shared j l).card : ℝ) * (g (a ∘ pick j) * g (a ∘ pick l)))) := by
  have h (j l : J → Y) :
      ((shared j l).card : ℝ) * (g (a ∘ pick j) * g (a ∘ pick l)) =
      ∑ v : J × Y, ((if j v.1 = v.2 then g (a ∘ pick j) else 0) *
        (if l v.1 = v.2 then g (a ∘ pick l) else 0)) := by
    rw [Fintype.sum_prod_type]
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true,mul_ite,mul_zero]
    rw [← sum_filter]
    simp [shared]
  simp only [h,avg_sum,scale,scale_right,deg,sq]

theorem joint (hg : ∀ x, 0 ≤ g x) (P : ℕ → ℝ)
    (hp : ∀ (s : Finset J) x, avg (iid μ J) (fun y => g (splice sᶜ x y)) ≤ P s.card)
    (j l : J → Y) :
    avg (iid μ (J × Y)) (fun a => g (a ∘ pick j) * g (a ∘ pick l)) ≤
      avg (iid μ J) g * P (shared j l).card := by
  have hf : ∀ u ∈ (shared j l)ᶜ, ∀ (a : J × Y → X) x,
      g (Function.update a (pick l u) x ∘ pick j) = g (a ∘ pick j) := by
    intro u hu a x
    congr 1
    funext r
    have h : pick j r ≠ pick l u := by
      intro h
      have hr : r = u := congrArg Prod.fst h
      subst r
      exact mem_compl.mp hu (mem_filter.mpr ⟨mem_univ _,congrArg Prod.snd h⟩)
    simp [Function.update_of_ne h]
  rw [fresh μ _ (inj l) _ _ g hf,← marginal μ _ (inj j) g,← scale_right]
  exact mono _ fun a => mul_le_mul_of_nonneg_left (hp _ _) (hg _)

theorem second (hg : ∀ x, 0 ≤ g x) (P : ℕ → ℝ)
    (hp : ∀ (s : Finset J) x, avg (iid μ J) (fun y => g (splice sᶜ x y)) ≤ P s.card) :
    avg (iid μ (J × Y)) (fun a => ∑ v, deg τ g a v ^ 2) ≤
    avg (iid μ J) g * avg τ (fun j => avg τ (fun l =>
      ((shared j l).card : ℝ) * P (shared j l).card)) := by
  simp_rw [squares]
  rw [swap,← scale]
  apply mono
  intro j
  rw [swap,← scale]
  apply mono
  intro l
  rw [scale,mul_left_comm (avg _ g)]
  exact mul_le_mul_of_nonneg_left (joint μ g hg P hp j l) (by positivity)
end Response.ER.Probe

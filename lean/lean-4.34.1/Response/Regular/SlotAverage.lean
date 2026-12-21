module

public import Response.Regular.SlotLimit
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def hit (f : X → Fin (n+1) → A × A) (a : A × A) (i : Fin (n+1)) (x : X) :=
  if f x i = a then (1:ℝ) else 0

def two (f : X → Fin (n+1) → A × A) (p : X → ℝ)
    (a b : A × A) (i j : Fin (n+1)) :=
  ∑ x, p x * hit f a i x * hit f b j x

omit [Fintype X] [Fintype A] in
theorem hit_count (f : X → Fin (n+1) → A × A) (a : A × A) (x : X) :
    (∑ i, hit f a i x) = counts f a x := by simp [hit,counts,siteCount]

omit [Fintype X] [Fintype A] in
theorem apart (f : X → Fin (n+1) → A × A) (a b : A × A) (x : X) (p : ℝ) :
    p * counts f a x * (counts f b x - if a = b then 1 else 0) =
      ∑ i, ∑ j ∈ univ.erase i, p * hit f a i x * hit f b j x := by
  rw [← hit_count f a,mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,Finset.sum_erase_eq_sub (mem_univ i),hit_count]
  by_cases e : f x i = a
  · simp [hit,e]
  simp [hit,e]

omit [Fintype A] in
theorem averaged (f : X → Fin (n+1) → A × A) (p : X → ℝ)
    (a b : A × A) {u : ℝ} (h : ∀ i j, i ≠ j → two f p a b i j = u) :
    pairs f p a b = ((n+1:ℕ):ℝ)*n*u := by
  unfold pairs
  simp only [apart]
  rw [sum_comm]
  have z (i : Fin (n+1)) :
      (∑ x, ∑ j ∈ univ.erase i, p x * hit f a i x * hit f b j x) = (n:ℝ)*u := by
    rw [sum_comm]
    refine (sum_congr rfl (fun j hj => h i j (Ne.symm (mem_erase.mp hj).1))).trans ?_
    simp
  simp only [z,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_assoc]

end Response.Regular.Slot

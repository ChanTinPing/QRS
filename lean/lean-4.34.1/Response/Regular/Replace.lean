module

public import Response.Regular.Reversal
public import Mathlib.Data.Finset.Max
@[expose] public section

noncomputable section
namespace Response.Regular
variable {I : Type*} [LinearOrder I]

def before (S : Finset I) (i : I) := S.filter fun k => k < i

theorem first_replace (S : Finset I) (v : I → ℝ) :
    (∏ i ∈ S, (1+v i)) = 1 + ∑ i ∈ S, v i*(∏ k ∈ before S i, (1+v k)) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have n : a ∉ s := fun m => (h a m).false
    have full : before (insert a s) a = s := by
      ext i
      simp only [before,Finset.mem_filter,Finset.mem_insert]
      exact ⟨fun ⟨e,k⟩ => e.resolve_left k.ne,fun e => ⟨Or.inr e,h i e⟩⟩
    have eq (i) (m : i ∈ s) : before (insert a s) i = before s i := by
      ext k
      simp only [before,Finset.mem_filter,Finset.mem_insert]
      exact ⟨fun ⟨e,l⟩ => ⟨e.resolve_left (l.trans (h i m)).ne,l⟩,
        fun ⟨e,l⟩ => ⟨Or.inr e,l⟩⟩
    rw [Finset.prod_insert n,Finset.sum_insert n,full,
      Finset.sum_congr (s₁:=s) (s₂:=s) (f:=fun i => v i*∏ k ∈ before (insert a s) i, (1+v k))
        (g:=fun i => v i*∏ k ∈ before s i, (1+v k)) rfl (by intro i m; rw [eq i m])]
    linarith only [ih]

/-- Terms of order at least two are grouped by the two greatest
modified positions. Only one shared prefix is used per pair. -/
def remainder₂ (S : Finset I) (v : I → ℝ) :=
  ∑ j ∈ S, ∑ i ∈ before S j, v j*v i*(∏ k ∈ before S i, (1+v k))

theorem second_replace (S : Finset I) (v : I → ℝ) :
    (∏ i ∈ S, (1+v i)) = 1 + (∑ i ∈ S, v i) + remainder₂ S v := by
  rw [first_replace,add_assoc]
  unfold remainder₂
  rw [← Finset.sum_add_distrib]
  apply congrArg (fun x : ℝ => 1+x)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [first_replace,mul_add,mul_one,Finset.mul_sum]
  apply congrArg (fun x : ℝ => v j+x)
  refine Finset.sum_congr rfl fun i hi => ?_
  have g : before (before S j) i = before S i := by
    ext k
    simp only [before,Finset.mem_filter]
    exact ⟨fun ⟨⟨a,_⟩,c⟩ => ⟨a,c⟩,fun ⟨a,c⟩ =>
      ⟨⟨a,c.trans (Finset.mem_filter.mp hi).2⟩,c⟩⟩
  rw [g,mul_assoc]

end Response.Regular

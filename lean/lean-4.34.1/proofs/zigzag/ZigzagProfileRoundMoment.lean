module

public import ZigzagProfileLine
public import ZigzagRepairNextProfile
@[expose] public section

/-! Charge the rounding error only at gap one. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair
variable {n c k x : ℕ} {y : ℝ} {f : ℕ → ℕ} {P : Finset (Block n)}

def weightSum (c : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ Ico 1 (c+1), (2:ℝ)^(c-i) * f i

theorem rounded_moment (hc : 2 ≤ c) (hf : Shape (c+1) x k y f) :
    weightSum c f ≤ k * moment c y + 2*((c+1:ℕ):ℝ)^2 := by
  have hm : moment c y = ∑ i ∈ Ico 1 (c+1), (2:ℝ)^(c-i) * p (c+1) y i := by
    rw [← reverse_sum]
    refine sum_congr rfl ?_
    intro j hj
    rw [Nat.sub_sub_self (mem_range.mp hj).le]
    rfl
  have hi : c-1 ∈ Ico 1 (c+1) := mem_Ico.mpr ⟨by omega,by omega⟩
  rw [hm,mul_sum,← sum_ite_eq' (Ico 1 (c+1)) (c-1) (fun _ => 2*((c+1:ℕ):ℝ)^2)
      |>.trans (ite_eq_left hi),← sum_add_distrib]
  apply sum_le_sum
  intro i hi'
  rw [← mul_left_comm]
  by_cases h : i=c-1
  · subst i
    rw [ite_eq_left rfl,Nat.sub_sub_self (by omega : 1 ≤ c),pow_one]
    have ht := hf.second.2
    rw [show c+1-2=c-1 by omega] at ht
    linarith only [ht]
  rw [ite_eq_right h,add_zero]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases mem_Ico.mp hi' with ⟨h1,h2⟩
  by_cases e : i=c
  · subst i
    exact hf.top.2
  exact (hf.small _ (mem_Ico.mpr ⟨h1,by omega⟩)).1

theorem histogram_sum (hp : ∀ D ∈ P, D.card ∈ Ico 1 (c+1))
    (hm : ∀ i ∈ Ico 1 (c+1), multiplicity P i = f i) (g : ℕ → ℝ) :
    ∑ D ∈ P, g D.card = ∑ i ∈ Ico 1 (c+1), g i * f i := by
  rw [← sum_fiberwise_of_maps_to (g:=fun D : Block n => D.card) hp]
  apply sum_congr rfl
  intro i hi
  rw [← hm _ hi,multiplicity,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun D hD => congrArg g (mem_filter.mp hD).2

#print axioms rounded_moment
#print axioms histogram_sum
end Response.Zigzag.Replica.Profile

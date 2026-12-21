module

public import Response.Regular.ResidualScore
@[expose] public section

open Finset Equiv Response.ER.Warning Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

variable {E V C : Type} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C] {n : ℕ}

def hits (x : StarTape V C (n+1)) (c : C) :=
  (wilds x).filter fun i => c ∈ Twin.menu (x i.1)

theorem collisions (x : StarTape V C (n+1)) :
    (∑ i ∈ wilds x, ∑ j ∈ (wilds x).erase i, shared x i j) ≤
      ∑ c, ((hits x c).card:ℝ)^2 := by
  let f (i : V × Fin (n+1)) (c : C) := if c ∈ Twin.menu (x i.1) then (1:ℝ) else 0
  have nn (i c) : 0 ≤ f i c := by unfold f; positivity
  have loss (i j) : shared x i j ≤ ∑ c, f i c * f j c := by
    have pos (c) (_ : c ∈ univ) := mul_nonneg (nn i c) (nn j c)
    unfold shared
    split
    · rename_i h
      obtain ⟨c,u,v⟩ := h
      exact le_trans (by simp [f,u,v] : (1:ℝ) ≤ f i c * f j c)
        (single_le_sum pos (mem_univ c))
    · exact sum_nonneg pos
  have total (c) : (∑ i ∈ wilds x, f i c) = (hits x c).card := by
    simp only [f,hits,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  calc
    _ ≤ ∑ i ∈ wilds x, ∑ j ∈ wilds x, ∑ c, f i c * f j c :=
      sum_le_sum fun i _ => le_trans
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => (shared_range x i j).1)
        (sum_le_sum fun j _ => loss i j)
    _ = _ := by
      simp only [sum_comm (s:=wilds x) (t:=univ),← mul_sum,← sum_mul,total,sq]

theorem mean_bound (x : StarTape V C (n+1)) (size : 1 < (wilds x).card)
    {A : ℝ} (cap : ∀ c, ((hits x c).card:ℝ) ≤ A) :
    SelfClass.target (wilds x) (shared x) ≤
      2 * Fintype.card C * A^2 / (wilds x).card := by
  have u : 2 ≤ ((wilds x).card:ℝ) := by exact_mod_cast size
  have z : ((wilds x).card:ℝ) ≤ 2*((wilds x).card-1:ℝ) := by linarith
  have h := (collisions x).trans (sum_le_sum (s:=univ)
    (fun c _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (cap c) 2))
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  rw [SelfClass.target,div_le_div_iff₀ (by linarith) (by linarith)]
  exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ Fintype.card C*A^2)).trans_eq (by ring))

end Response.Regular.Residual

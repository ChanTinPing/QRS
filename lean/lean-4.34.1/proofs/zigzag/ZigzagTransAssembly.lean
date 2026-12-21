module

public import ZigzagTransEntry
@[expose] public section

/-! The transition first and second moments feed the actual conditional
colouring criterion. The sparse sum uses the exact ratio of four masses
and the large-overlap sum uses the one-sided cutoff only. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}

variable {G : Graph n} {K g m : ℕ} {D ε η δ : ℝ}
  {I : Type} [Fintype I]

theorem sum_supported (f : Graph n → ℝ) (h : ∀ X, f X ≠ 0 → X ∈ fibre Y) :
    ∑ X ∈ fibre Y, f X = ∑ X, f X := by
  exact sum_subset (subset_univ _) (fun X _ hx => Classical.byContradiction fun nz => hx (h X nz))

theorem budget (a : I → Entry G b K g) (c : I → ℝ) (nn : ∀ i, 0 ≤ c i)
    (mass : ∑ i, c i = 1) (geom : Witness.Geometry n (b-1) g m D)
    (Ω Λ : I → I → Prop)
    (split : ∀ i j X, (a i).active m D X → (a j).active m D X → Ω i j ∨ Λ i j)
    (first : ∑ i, c i * (a i).loss ≤ ε)
    (short : (fibre (seen G b)).card *
      (∑ i, ∑ j, c i * c j * (if Ω i j then (a i).short (a j) else 0)) ≤ 1+η)
    (long : (fibre (seen G b)).card *
      (∑ i, ∑ j, c i * c j * (if Λ i j then (a i).long (a j) else 0)) ≤ δ) :
    ConditionalBudget G b K (2*(8/D+ε)+(η+δ)) := by
  let N : ℝ := (fibre (seen G b)).card
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let q (X : Graph n) := ∑ i, c i * (a i).p m D X
  have support (X) (h : q X ≠ 0) : X ∈ fibre (seen G b) ∧ OnFibre G X b K := by
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hx,ho,_⟩ := Entry.support (right_ne_zero_of_mul hi)
    exact ⟨hx,ho⟩
  have h₁ : 1-(8/D+ε) ≤ ∑ X, q X := by
    unfold q
    rw [sum_comm]
    calc
      _ ≤ ∑ i, c i * (1-(8/D+(a i).loss)) := by
        simp only [mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,← sum_mul,mass,one_mul]
        linarith only [first]
      _ ≤ _ := sum_le_sum fun i _ => by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((a i).first geom) (nn i)
  have h₂ : N * (∑ X, (q X)^2) ≤ 1+(η+δ) := by
    have he (X : Graph n) :
        (q X)^2 = ∑ i, ∑ j, c i * c j * ((a i).p m D X * (a j).p m D X) := by
      unfold q
      rw [sq,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
    have hp : (∑ X, (q X)^2) =
        ∑ i, ∑ j, c i * c j * (∑ X, (a i).p m D X * (a j).p m D X) := by
      simp only [he,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    rw [hp,← add_assoc]
    refine le_trans ?_ (add_le_add short long)
    rw [← mul_add,← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) hN
    intro i _
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((a i).pair (a j) m D _ _ (split i j))
      (mul_nonneg (nn i) (nn j))
  refine ConditionalBudget.of_moments (fun X => N*q X)
    (fun X _ hx => (support X (right_ne_zero_of_mul hx)).2) ?_ ?_
  · rw [← mul_sum,sum_supported q (fun X h => (support X h).1)]
    exact mul_le_mul_of_nonneg_left h₁ hN
  simp only [mul_pow,← mul_sum]
  rw [sum_supported (fun X => (q X)^2)
    (fun X h => (support X (fun eq => h (by simp [eq]))).1),sq N,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ hN
#print axioms budget

end Response.Zigzag.Replica.FibreRepair.Transition
end

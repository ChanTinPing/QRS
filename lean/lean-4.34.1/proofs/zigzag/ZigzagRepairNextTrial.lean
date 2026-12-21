module

public import ZigzagRepairNextProjection
@[expose] public section

/-! A trial consists of observed independent classes and a residual
template. Uniformly permute that template and average its normalized
proper weighted laws. No independence from the test graph is assumed. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

structure Trial (G : Graph n) (b K : ℕ) (room : Block n → Prop) where
  T : Finset (Label n b)
  U : Finset (Label n (b+1))
  small : T ⊆ seen G b
  large : U ⊆ seen G (b+1)
  P : Finset (Block n)
  k : ℕ
  partition : P ∈ parts (left T U) b k
  budget : k + T.card + U.card ≤ K
  size : room (left T U)
  w : Equiv.Perm (left T U) → Graph n → ℝ
  nonneg : ∀ σ X, 0 ≤ w σ X
  mono : ∀ σ X Z, X.val ⊆ Z.val → w σ X ≤ w σ Z

def TailBound (Y : Finset (Label n b)) (room : Block n → Prop) (t δ : ℝ) : Prop :=
  ∀ (V : Block n) (P : Finset (Block n)) (k : ℕ)
    (weight : Equiv.Perm V → Graph n → ℝ),
    P ∈ parts V b k → room V → (∀ σ X, 0 ≤ weight σ X) →
    (∀ σ X Z, X.val ⊆ Z.val → weight σ X ≤ weight σ Z) →
    averageDamageTail Y V P weight t ≤ δ

theorem tailBound_good {u b : ℕ → ℕ} {room : (i : ℕ) → Block (u i) → Prop}
    {v w : ℝ} {i : ℕ} {G : Graph (u i)}
    (h : G ∉ damageTailExceptional u b room v w i) :
    TailBound (seen G (b i)) (room i) ((u i:ℝ)^w) ((u i:ℝ)^(v-w)) := by
  intro V P k weight hp hr hn hm
  exact le_of_not_gt fun high =>
    h (mem_filter.mpr ⟨mem_univ _,V,P,k,weight,hp,hr,hn,hm,high⟩)

variable {G : Graph n} {K r : ℕ} {room : Block n → Prop} {t δ : ℝ}

def Trial.density (a : Trial G b K room) (X : Graph n) : ℝ :=
  Fintype.card (Graph n) * ((∑ σ : Equiv.Perm (left a.T a.U),
    properBias (internal (rename σ.symm a.P)) (a.w σ) X) / (left a.T a.U).card.factorial)

theorem Trial.test_le (a : Trial G b K room) (hb : 2 ≤ b) (hr : t ≤ (r:ℝ)+1)
    (σ : Equiv.Perm (left a.T a.U)) (X : Graph n) :
    let F := internal (rename σ.symm a.P)
    properBias F (a.w σ) X * graphTest (seen G b) (fun H => K+r < chi H) X ≤
      properBias F (a.w σ) X * ∑ H, if t ≤ ((damagedInternal (seen G b) F X H).card:ℝ)
        then repairKernel (seen G b) X H else 0 := by
  intro F
  by_cases good : Disjoint X.val F
  · apply mul_le_mul_of_nonneg_left _ (properBias_dominated F _ (a.nonneg σ) (a.mono σ) |>.nonneg X)
    apply sum_le_sum
    intro H _
    by_cases zero : repairKernel (seen G b) X H = 0
    · simp [zero]
    have compat := larger hb (repairKernel_support zero).1 (Nat.le_succ b)
    have hx := chi_le_repaired_append zero a.T a.U a.small (compat.symm ▸ a.large)
      (rename σ.symm a.P) (Slots.legal σ.symm a.partition) good
    split_ifs with bad loss loss
    · exact le_rfl
    · have hlarge : r+1 ≤ (damagedInternal (seen G b) F X H).card := by
        have budget := a.budget
        change chi H ≤ a.k + a.T.card + a.U.card + (damagedInternal (seen G b) F X H).card at hx
        omega
      exact (loss (hr.trans (by exact_mod_cast hlarge))).elim
    · exact repairKernel_nonneg _ _ _
    · exact le_rfl
  simp [properBias,good]

theorem Trial.mean_le (a : Trial G b K room) (hb : 2 ≤ b) (hr : t ≤ (r:ℝ)+1)
    (hd : TailBound (seen G b) room t δ) :
    finiteMean (fun X => a.density X * graphTest (seen G b) (fun H => K+r < chi H) X) ≤ δ := by
  refine le_trans ?_ (hd _ _ _ _ a.partition a.size a.nonneg a.mono)
  unfold finiteMean Trial.density averageDamageTail
  simp only [mul_assoc,← mul_sum,div_mul_eq_mul_div, sum_mul, ← sum_div]
  rw [mul_div_cancel_left₀ _ (by positivity),sum_comm]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun σ _ => sum_le_sum fun X _ => a.test_le hb hr σ X) (by positivity)

#print axioms Trial.mean_le

end Response.Zigzag.Replica.FibreRepair

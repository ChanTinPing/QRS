module

public import Response.Regular.TwoCharge
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {ι A B Γ Δ D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {R : PinRule ι A Γ} {S : PinRule ι B Δ}

def retainedSite (proj : D → A) (σ : D → B) (I : Finset A) (J : Finset B)
    (f : D → Bool → Bool → ℝ) :=
  |∑ b, if proj b ∈ I ∨ σ b ∈ J then 0 else f b false false|

def activeSite (proj : D → A) (σ : D → B) (I : Finset A) (J : Finset B)
    (f : D → Bool → Bool → ℝ) :=
  ∑ b, if proj b ∈ I ∨ σ b ∈ J then |stampMass proj σ I J f b| else 0

theorem charged_block (V : PinView R) (W : PinView S) (I : Finset A) (J : Finset B)
    (proj : D → A) (σ : D → B) (f g : ι → D → Bool → Bool → ℝ)
    {M : ℝ} (hm : 1 ≤ M) (z : ℝ) :
    let w := fun i b s t => f i b s t + z*g i b s t
    let r := I.card+J.card
    let U := fun i => retainedSite proj σ I J (w i)
    let D' := fun i => chargedSite proj σ I J (g i) M
    (∑ i, activeSite proj σ I J (w i)) ≤ r*M →
    (∑ x ∈ selectionBlock V W I J,
      |twiceMarked Finset.univ (siteSum R S proj σ f x.1 x.2) (siteSum R S proj σ g x.1 x.2) z|) ≤
    M^r * exp (2+(r:ℝ)-∑ i, (1-U i)) * (∑ i, D' i)^2 := by
  intro w r U D' avg
  let b := fun i => activeSite proj σ I J (w i)/M - (1-U i)
  have p : 0 < M := by linarith
  have h (i) : -1 ≤ b i := by
    have u : 0 ≤ activeSite proj σ I J (w i) := by
      refine Finset.sum_nonneg fun _ _ => ?_
      split <;> first | exact abs_nonneg _ | exact le_rfl
    have v : 0 ≤ U i := abs_nonneg _
    unfold b
    linarith only [v,div_nonneg u p.le]
  have q (i) : chargedSite proj σ I J (w i) M ≤ 1+b i := by
    refine (unmarked_charge proj σ I J (w i) hm).trans_eq ?_
    unfold b U activeSite retainedSite
    ring
  have u : 2 + (∑ i, b i) ≤ 2+(r:ℝ)-∑ i, (1-U i) := by
    unfold b
    rw [Finset.sum_sub_distrib]
    have g := (div_le_iff₀ p).mpr avg
    simp only [div_eq_mul_inv,← Finset.sum_mul] at g ⊢
    linarith only [g]
  have nn (i) : 0 ≤ D' i := charge_nonneg proj σ I J _ hm
  refine (discounted_twice V W I J proj σ f g hm z).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg p.le r)
  rw [sq,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc,Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
    (fun j _ _ => mul_nonneg (mul_nonneg (exp_pos _).le (nn i)) (nn j)))
  refine Finset.sum_le_sum fun j jh => ?_
  refine (two_charge_bound proj σ I J f g hm z b h q (Finset.mem_erase.mp jh).1).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_le_exp.mpr u) (nn i)) (nn j)

end Response.Regular

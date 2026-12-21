module

public import Response.Regular.SingleMark
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {ι A B Γ Δ D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {R : PinRule ι A Γ} {S : PinRule ι B Δ}

theorem single_block (V : PinView R) (W : PinView S) (I : Finset A) (J : Finset B)
    (proj : D → A) (σ : D → B) (f g : D → Bool → Bool → ℝ)
    {M : ℝ} (hm : 1 ≤ M) (z : ℝ)
    (one : ∀ {i j : ι}, j ≠ i → ∀ x ∈ selectionBlock V W I J,
      pairedSlots V W x i = (∅,∅) ∨ pairedSlots V W x j = (∅,∅)) :
    let w := fun a s t => f a s t + z*g a s t
    let r := I.card+J.card
    let U := retainedSite proj σ I J w
    let G := chargedSite proj σ I J g M
    let E := retainedSite proj σ I J g
    let d := (Fintype.card ι:ℝ)
    d * activeSite proj σ I J w ≤ r*M →
    (∑ x ∈ selectionBlock V W I J,
      |twiceMarked Finset.univ (siteSum R S proj σ (fun _ => f) x.1 x.2)
        (siteSum R S proj σ (fun _ => g) x.1 x.2) z|) ≤
    M^r * exp (2+(r:ℝ)-d*(1-U)) * (2*(d*E)*(d*G)) := by
  intro w r U G E d avg
  let b := activeSite proj σ I J w/M - (1-U)
  have p : 0 < M := by linarith
  have h : -1 ≤ b := by
    have u : 0 ≤ activeSite proj σ I J w := by
      refine Finset.sum_nonneg fun _ _ => ?_
      split <;> first | exact abs_nonneg _ | exact le_rfl
    have v : 0 ≤ U := abs_nonneg _
    unfold b
    linarith only [v,div_nonneg u p.le]
  have q : chargedSite proj σ I J w M ≤ 1+b := by
    refine (unmarked_charge proj σ I J w hm).trans_eq ?_
    unfold b U activeSite retainedSite
    ring
  have u : 2 + d*b ≤ 2+(r:ℝ)-d*(1-U) := by
    unfold b
    rw [mul_sub,← mul_div_assoc]
    linarith only [(div_le_iff₀ p).mpr avg]
  let P := fun (x : Γ × Δ) (i j : ι) =>
    ∏ l, |siteSum R S proj σ (twoSlotTest (fun _ => f) (fun _ => g) z i j) x.1 x.2 l|
  have e (x : Γ × Δ) :
      |twiceMarked Finset.univ (siteSum R S proj σ (fun _ => f) x.1 x.2)
        (siteSum R S proj σ (fun _ => g) x.1 x.2) z| ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, P x i j := by
    rw [twice_as_product]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    simp only [P,Finset.abs_prod]
  have ne : 0 ≤ E := abs_nonneg _
  have ng : 0 ≤ G := charge_nonneg proj σ I J g hm
  let L := 2*(M^r*(exp (2+d*b)*E*G))
  have nl : 0 ≤ L := by unfold L; positivity
  refine (Finset.sum_le_sum fun x _ => e x).trans ?_
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ _ : ι, ∑ _ : ι, L) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
      (fun _ _ _ => nl))
    exact Finset.sum_le_sum fun j jh => single_mark V W I J proj σ f g hm z b h q
      (Finset.mem_erase.mp jh).1 (one (Finset.mem_erase.mp jh).1)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change d*(d*L) ≤ _
  have nd : 0 ≤ d := Nat.cast_nonneg _
  refine le_trans (b := M^r * exp (2+d*b) * (2*(d*E)*(d*G))) ?_ ?_
  · unfold L; exact le_of_eq (by ring)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr u)
      (by positivity)) (by positivity)

end Response.Regular

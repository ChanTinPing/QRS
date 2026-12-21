module

public import Response.Regular.InputMenu
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular
variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
theorem tape_marginal (s : Finset V) (w : C → ℝ) (h : ∑ c, w c = 1) (P : ↥s → C → Prop) :
    (∑ x : V → C, if ∀ i : ↥s, P i (x i) then ∏ i, w (x i) else 0) =
      ∏ i : ↥s, ∑ c, if P i c then w c else 0 := by
  let f := fun i c => if g : i ∈ s then (if P ⟨i,g⟩ c then w c else 0) else w c
  have e (x : V → C) : (if ∀ i : ↥s, P i (x i) then ∏ i, w (x i) else 0) =
      ∏ i, f i (x i) := by
    split
    next p =>
      exact prod_congr rfl fun i _ => by
        by_cases g : i ∈ s
        · have v : P ⟨i,g⟩ (x i) := p ⟨i,g⟩
          simp [f,g,v]
        · simp [f,g]
    next p =>
      push Not at p
      obtain ⟨⟨i,g⟩,hi⟩ := p
      exact (prod_eq_zero (mem_univ i) (by simp [f,g,hi])).symm
  rw [sum_congr rfl (fun x _ => e x),← Fintype.prod_sum (κ:=fun _ : V => C) f,
    ← prod_subset (subset_univ s) (fun i _ hi => by simp [f,hi,h]),
    prod_subtype s (p:=fun i => i ∈ s) (fun i => Iff.rfl)]
  exact prod_congr rfl fun i _ => by simp [f,i.property]

theorem prescribed_tape (s : Finset V) {d : ℕ} (a b : ↥s → C)
    (h : ∀ v, a v ≠ b v) (D : ↥s → Finset (Fin d)) (c : ↥s → Fin d → C)
    {p R B : ℝ} (hp : 0 ≤ p) (u : 0 ≤ 1 - Fintype.card C*p)
    (q : 0 ≤ 1 - 2*p) (hz : 0 < Z p (Fintype.card C) d)
    (cap : 1 - Fintype.card C*p + p ≤ (1-2*p)*R)
    (site : (1-2*p)^d / Z p (Fintype.card C) d ≤ B) (hr : 0 ≤ R) :
    (∑ x : V → Fin d → Option C,
      if ∀ v : ↥s, ∀ i, x v i ∈ inputMenu (a v) (b v) (D v) (c v) i
      then ∏ v, starLaw p (x v) else 0) ≤ B^s.card * R^(∑ v, (D v).card) := by
  let P := fun v : ↥s => fun y : Fin d → Option C =>
    ∀ i, y i ∈ inputMenu (a v) (b v) (D v) (c v) i
  have nn (x : Fin d → Option C) : 0 ≤ starLaw p x := by
    refine div_nonneg ?_ hz.le
    split
    · exact prod_nonneg fun i _ => by cases x i <;> assumption
    · exact le_rfl
  refine le_trans ?_ ((tape_marginal s (starLaw p) (star_total hz) P).trans_le ?_)
  · refine sum_le_sum fun x _ => ?_
    by_cases g : ∀ v : ↥s, P v (x v) <;> unfold P at * <;> simp [g]
  calc
    _ ≤ ∏ v : ↥s, B * R^(D v).card := by
      refine prod_le_prod₀ (fun _ _ => sum_nonneg fun x _ => by split <;> first | exact nn _ | exact le_rfl) ?_
      intro v _
      refine le_trans ?_ (prescribed_star (h v) (D v) (c v) hp u q hz cap site hr)
      refine sum_le_sum fun x _ => ?_
      by_cases g : P v x <;> unfold P at * <;> simp [g]
    _ = _ := by rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,prod_pow_eq_pow_sum]

end Response.Regular

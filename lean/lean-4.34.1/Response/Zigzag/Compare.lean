module

public import Response.Zigzag.Replace
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Palm
variable {I Ω : Type} [Fintype Ω] {P : Palm I Ω}
  {i : I} {s : Finset I} {d : I → I → ℝ} {f : Finset I → ℝ}

def price (P : Palm I Ω) (s : Finset I) (d : I → I → ℝ) :=
  (∑ j ∈ s, ∑ k ∈ s, if j = k then 0 else P.cov j k * d j k) / 2

theorem price_step (P : Palm I Ω) (hs : ∀ i j, d i j = d j i) (hi : i ∉ s) :
    P.price (insert i s) d = P.price s d + ∑ j ∈ s, P.cov i j * d i j := by
  unfold price
  rw [sum_insert hi,sum_insert hi,ite_eq_left rfl,zero_add]
  have h1 : (∑ j ∈ s, if i = j then 0 else P.cov i j * d i j) =
      ∑ j ∈ s, P.cov i j * d i j :=
    sum_congr rfl fun j hj => ite_eq_right (show i ≠ j from fun he => hi (he.symm ▸ hj))
  have h2 (j : I) (hj : j ∈ s) :
      (∑ k ∈ insert i s, if j = k then 0 else P.cov j k * d j k) =
      P.cov i j * d i j + ∑ k ∈ s, if j = k then 0 else P.cov j k * d j k := by
    rw [sum_insert hi,ite_eq_right (show j ≠ i from fun he => hi (he ▸ hj)),P.cov_symm j i,hs j i]
  rw [h1,sum_congr rfl h2,sum_add_distrib]
  ring

theorem Bound.compare (h : P.Bound s d f) (hs : ∀ i j, d i j = d j i) :
    P.actual s f ≤ Fintype.card Ω * P.iid s f + P.price s d := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [actual,iid,price]
  | @insert i s hi ih =>
    have he := ih h.restrict
    have ha := ih (h.add hi)
    have hp := P.range i
    apply (h.replace hi).trans
    rw [iid_step P hi,price_step P hs hi]
    apply le_trans (add_le_add_left (add_le_add
      (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left ha hp.1)) _)
    exact le_of_eq (by ring)
end Response.Zigzag.Palm

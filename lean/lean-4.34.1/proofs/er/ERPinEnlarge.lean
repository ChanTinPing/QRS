module

public import ERPinReplace
@[expose] public section

/-! Inserting a disjoint set of addresses only charges its mass.
The old record already includes the relabelled address. -/
noncomputable section
namespace Response.ERLower
open Equiv Finset Response.ER Response.ER.Probe Response.SATGraph
open scoped Classical

variable {X S T J : Type} [Fintype X] [Fintype S] [Fintype T] [Fintype J]
    [Nonempty S] [Nonempty T]

theorem uniform_scale (f : S → ℝ) :
    (Fintype.card S:ℝ)*avg (uniform S) f = ∑ s, f s := by
  have hn : (Fintype.card S:ℝ) ≠ 0 := by positivity
  simp only [avg,uniform,← mul_sum,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

theorem enlarge_step (e : S ⊕ J ≃ T) (u : S → X) (v : T → X)
    (same : ∀ s, v (e (.inl s)) = u s) (D : ℝ)
    (f : X → ℝ) (osc : ∀ x y, f x ≤ f y + D) :
    avg (push (uniform S) u) f ≤ avg (push (uniform T) v) f +
      (Fintype.card J:ℝ)*D / Fintype.card T := by
  rw [avg_push,avg_push]
  let a := avg (uniform S) (fun s => f (u s))
  have gap (j : J) : a ≤ f (v (e (.inr j))) + D :=
    (Probe.mono (uniform S) (fun s => osc (u s) (v (e (.inr j))))).trans_eq (avg_const _ _)
  have tail := sum_le_sum (s:=univ) (fun j _ => gap j)
  rw [sum_add_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at tail
  have tot : (Fintype.card T:ℝ) = Fintype.card S + (Fintype.card J:ℝ) := by
    exact_mod_cast (Fintype.card_congr e).symm.trans Fintype.card_sum
  have ht : 0 < (Fintype.card T:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,mul_div_cancel₀ _ ht.ne',uniform_scale,← Equiv.sum_comp e,
    Fintype.sum_sum_type]
  simp_rw [same]
  rw [← uniform_scale,tot]
  unfold a at tail
  linarith only [tail]

theorem enlarge_records (e : S ⊕ J ≃ T) (u : S → X) (v : T → X)
    (same : ∀ s, v (e (.inl s)) = u s) {D : ℝ} (pos : 0 ≤ D)
    {t : ℕ} (F : (Fin t → X) → ℝ) (short : ∀ x y, F x ≤ F y + recordCost D x y) :
    avg (iid (push (uniform S) u) _) F ≤ avg (iid (push (uniform T) v) _) F +
      t*((Fintype.card J:ℝ)*D / Fintype.card T) :=
  iid_records _ _ pos (enlarge_step e u v same D) F short

#print axioms enlarge_records
end Response.ERLower

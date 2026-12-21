module

public import ERResidualHoleAverage
public import ERResidualAddress
public import ERReportRestoredVisible
@[expose] public section

/-! Numbering-independent averages over visible free addresses. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction


variable {S : Type} [Fintype S] {H : ℕ} [NeZero H]


private theorem scale_bound {t : ℕ} {a b s y C : ℝ}
    (ha : |a| ≤ C) (hb : |b| ≤ C) (hs : |s| ≤ t*C)
    (h : H * (y-b) = a - s + (t*b-b)) :
    |y-b| ≤ C * (2 * ((t:ℝ)+1) / H) := by
  have hp : (0:ℝ) < H := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne H)
  rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm,← abs_of_pos hp,← abs_mul,h]
  have htb : |(t:ℝ)*b| ≤ t*C := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  refine (abs_add_le _ _).trans ?_
  linarith only [ha,hb,hs,htb,abs_sub a s,abs_sub ((t:ℝ)*b) b]

variable [Nonempty S] {T t H' : ℕ} [NeZero H'] {Y A : Type}
    (R : Finset S) (r : S) (hr : r ∈ R)
    (e : Fin t ≃ SiblingSlots R r)
    (G : Graph (OldSlots R)) (v : SiblingSlots R r → OldSlots R)
    (d : Fin H' ≃ {x : OldSlots R // ∀ z, ¬ G x z})

include e in
theorem graph_average_move (o : PhysicalRecord T Y S A)
    (ho : o.2.1 = encodedActualGraph R r hr (G,v))
    (hv : Function.Injective v) (hh : ∀ j y, ¬ G (v j) y)
    (hc : H + t = H' + 1) (f : S → ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |avg (graphDraw H o) f - avg (uniform (Fin H')) (fun i => f (d i).val.val)| ≤
      C * (2 * ((t:ℝ)+1) / H) := by
  have hj := (Fintype.card_congr e).symm.trans (Fintype.card_fin t)
  have hd := (Fintype.card_congr d).symm.trans (Fintype.card_fin H')
  have hn : Fintype.card {x : S // ∀ z, ¬ o.2.1 x z} = H := by
    rw [ho]
    have h := hole_card R r hr G v hv hh
    rw [hj,hd] at h
    omega
  refine scale_bound (hf r) ?_ (s := ∑ j, f (v j).val) ?_ ?_
  · exact (Reverse.avg_abs _ (g := fun _ => C) (fun i => hf _)).trans_eq (avg_const _ C)
  · exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => hf _)).trans_eq
      (by simp [hj]))
  · have hn' := sum_graphDraw o hn f
    rw [ho] at hn'
    have he := hole_remove R r hr G v hv hh f
    rw [← hn',← sum_numbered G d (fun x => f x.val)] at he
    have hw : (H:ℝ) + t = H' + (1:ℝ) := by exact_mod_cast hc
    linear_combination he - (avg (uniform (Fin H')) (fun i => f (d i).val.val)) * hw

#print axioms graph_average_move
end Response.ERLower.Macro

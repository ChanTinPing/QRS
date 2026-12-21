module

public import SATMidBill
public import SATMidReduce
@[expose] public section

/-! Two scalar checks control both Hilbert subspaces. In the complement
we interpolate the two secant factors by the cubic Young inequality. -/

noncomputable section
namespace Response.SATSign.Middle
open MeasureTheory
open SAT
open scoped RealInnerProductSpace
attribute [local instance] arm_prob

def envelope (H : Param → ℝ) (r : Place) :=
  delta r * (cube (H r.2)^2 * cube (H r.1))

theorem envelope_ge {H : Param → ℝ} (h : ∀ p, 1 ≤ H p) (r : Place) :
    delta r ≤ envelope H r :=
  le_mul_of_one_le_right (abs_nonneg _)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (cube_ge (h _))) (cube_ge (h _)))

namespace Mix
variable {n : ℕ} {m : Mix n} {H : Param → ℝ}

theorem Schur.axis (h : m.Schur 2 H) : m.PropagatesAxis H := by
  intro z C hC hz p
  apply le_trans (m.eval_bound z (p,p) (fun i u => C * m.rateCard 2 H p i u)
    (fun i => (h.int p i).const_mul C) ?_)
  · rw [bill_mul]
    exact mul_le_mul_of_nonneg_left (h.le p) hC
  intro i u
  let x := shrink (m.site i) p
  have he (e : Bool) : |m.payment z (x,x) e (readArms u)| ≤
      C * tariff 2 H x e (readArms u) := by
    rw [payment,abs_mul,abs_of_nonneg (amount_nn _ _ _),amount_axis,tariff,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hz _) (sq_nonneg _)
  rw [rateCard,show 2-2=0 by decide,pow_zero,one_mul,both,both,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (he true) (he false))

private def factor (H : Param → ℝ) (r : Place) (C : ℝ) := C * envelope H r

private theorem secant_payment (h : m.Schur 3 H) (z : Space) (C : ℝ) (hC : 0 ≤ C)
    (hz : m.Controls z (envelope H) C) (r : Place) (i : Fin n) (e : Bool) (q : Place) :
    |m.payment z (damp (m.site i) r) e q| ≤
      factor H r C * ((2/3 / H r.2) * ((m.site i).val *
        tariff 3 H (shrink (m.site i) r.2) e q) +
        (1/3 / H r.1) * ((m.site i).val * tariff 3 H (shrink (m.site i) r.1) e q)) := by
  let b := m.site i
  let s := damp b r
  let t := shifted e q s
  have h₀ := split_bound (slope_nn e q s.2) (slope_nn e q s.1)
    (h.large t.2) (h.large t.1) (h.large r.2) (h.large r.1)
  have h₁ := mul_le_mul_of_nonneg_left h₀
    (show 0 ≤ C * (b.val * delta r) from mul_nonneg hC (mul_nonneg b.property.1 (abs_nonneg _)))
  rw [payment,abs_mul,abs_of_nonneg (amount_nn _ _ _)]
  refine (mul_le_mul_of_nonneg_left (hz t) (amount_nn _ _ _)).trans ?_
  change amount e q s * (C * (delta (shifted e q s) *
    (cube (H t.2)^2 * cube (H t.1)))) ≤ _
  rw [mul_left_comm _ C,← mul_assoc (amount e q s),secant,show delta s = b.val*delta r from
    delta_damp b r]
  apply le_trans _ (le_trans h₁ _)
  · exact le_of_eq (by ring)
  · change _ ≤ C*(delta r*(cube (H r.2)^2*cube (H r.1))) *
      (2/3/H r.2*(b.val*(slope e q s.2^3*H t.2))+1/3/H r.1*(b.val*(slope e q s.1^3*H t.1)))
    exact le_of_eq (by ring)

theorem Schur.secants (h : m.Schur 3 H) : m.Propagates (envelope H) := by
  intro z C hC hz r
  let a := 2/3/H r.2
  let b := 1/3/H r.1
  let F := m.rateCard 3 H r.2
  let G := m.rateCard 3 H r.1
  let L := factor H r C
  have h₁ : 0 < H r.1 := zero_lt_one.trans_le (h.large _)
  have h₂ : 0 < H r.2 := zero_lt_one.trans_le (h.large _)
  have hf (i : Fin n) : Integrable (fun u => a * F i u) nullPriorArms :=
    (h.int r.2 i).const_mul a
  have hg (i : Fin n) : Integrable (fun u => b * G i u) nullPriorArms :=
    (h.int r.1 i).const_mul b
  apply le_trans (m.eval_bound z r (fun i u => L * (a * F i u + b * G i u))
    (fun i => ((hf i).add (hg i)).const_mul L) ?_)
  · rw [bill_mul,m.bill_add hf hg,bill_mul,bill_mul]
    have ha : a * m.bill F ≤ 2/3 :=
      (mul_le_mul_of_nonneg_left (h.le _) (show 0 ≤ a by unfold a; positivity)).trans_eq
        (div_mul_cancel₀ _ h₂.ne')
    have hb : b * m.bill G ≤ 1/3 :=
      (mul_le_mul_of_nonneg_left (h.le _) (show 0 ≤ b by unfold b; positivity)).trans_eq
        (div_mul_cancel₀ _ h₁.ne')
    exact mul_le_of_le_one_right (mul_nonneg hC
      ((show 0 ≤ delta r from abs_nonneg _).trans (envelope_ge h.large r))) (by linarith)
  intro i u
  rw [both]
  apply (abs_add_le _ _).trans
  apply (add_le_add (secant_payment h z C hC hz r i true (readArms u))
    (secant_payment h z C hC hz r i false (readArms u))).trans
  simp only [L,a,b,F,G,rateCard,both,show 3-2=1 by decide,pow_one]
  exact le_of_eq (by ring)

theorem Schur.diagonal_estimate (h : m.Schur 2 H) {z : Space} (hz : z ∈ central) :
    gain * ⟪z,operator z⟫ ≤ ‖m.undo.act z‖^2 := m.axis_bound h.large h.axis hz

theorem Schur.complement_estimate (h : m.Schur 3 H) {z : Space} (hz : z ∈ off) :
    gain * ⟪z,operator z⟫ ≤ ‖m.undo.act z‖^2 := m.off_bound (envelope_ge h.large) h.secants hz

end Mix
end Response.SATSign.Middle

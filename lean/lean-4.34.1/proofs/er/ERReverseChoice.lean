module

public import ERReverseCommon
public import ERReverseContraction
@[expose] public section

/-! A single representative for each forward half is chosen from
the actual supported letters. The first comparison changes only
the bare reverse label, and the second only its letter. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)
    (Γ : Channel (Letters hd hk H))

theorem variation_via {A : Type} [Fintype A] (Γ : Channel A) (p : Probe.Law A) (a b c : A) :
    variation Γ p a c ≤ variation Γ p a b + variation Γ p c b := by
  have int (x y) : Integrable (fun q => |likelihood p x q - likelihood p y q|) Γ.toMeasure :=
    ((likelihood_cont p x).sub (likelihood_cont p y)).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [variation,variation,variation,← integral_add (int a b) (int c b)]
  refine integral_mono (int a c) ((int a b).add (int c b)) fun q => ?_
  dsimp only
  rw [abs_sub_comm (likelihood p c q)]
  exact abs_sub_le _ _ _

def together (a : Tag H.J k) :=
  supply hd (baseStars hk H) a * shellCharge hd hk H Γ (Gauge.root _) a +
    2 * halfMass hk H a.2 * (halfMass hk H a.1 * ∑ b, colourCharge hd hk H Γ b a.1)

theorem together_nn (a : Tag H.J k) : 0 ≤ together hd hk H Γ a :=
  add_nonneg (mul_nonneg (supply_nonneg _ _ _) (Gauge.nonneg _ _ fun _ =>
    charge_nn _ _ _ _ _ _)) (mul_nonneg (mul_nonneg (by norm_num) (half_nn _ _ _))
    (mul_nonneg (half_nn _ _ _) (sum_nonneg fun _ _ => colour_nn _ _ _ _ _ _)))

theorem together_sum :
    ∑ a, together hd hk H Γ a =
      totalCharge hd hk H Γ (Gauge.root _) + 2 * colourTotal hd hk H Γ := by
  unfold together
  rw [sum_add_distrib]
  refine congrArg (_ + ·) ?_
  rw [Fintype.sum_prod_type,colourTotal]
  simp only [← sum_mul,← mul_sum,half_total,mul_one]
  unfold colourMean
  rw [sum_comm]
  simp only [← mul_sum]

theorem forward_positive (hs : Stationary hk H.ν H.U hd H.build) (a : Letters hd hk H) :
    0 < halfMass hk H a.val.1 := by
  have ok := (live_parts hd hk H a (centre (H.U a.val.1.1))).1
  have pos := a.property.trans_le (edge_bounds hd hk H hs a.val ok).2
  exact pos_of_mul_pos_left (pos_of_mul_pos_right pos (by norm_num)) (half_nn _ _ _)

variable (hs : Stationary hk H.ν H.U hd H.build) (z : H.J)
    (hz : ∀ i, 0 < halfMass hk H (z,i))

include hs hz in
theorem live_at (a : Letters hd hk H) (i : Option (Fin k)) (ok : compatible a.val.1.2 i = 1) :
    0 < supply hd (baseStars hk H) (a.val.1,z,i) :=
  (mul_pos (forward_positive hd hk H hs a) (hz i)).trans_le
    (edge_bounds hd hk H hs (a.val.1,z,i) ok).1

def representative (a : Letters hd hk H) : Letters hd hk H :=
  ⟨(a.val.1,z,none),live_at hd hk H hs z hz a none (by simp [compatible])⟩

include hs hz in
theorem representative_cost (a : Letters hd hk H) :
    (priorTag hd hk H).w a * variation Γ (priorTag hd hk H) a (representative hd hk H hs z hz a)
      ≤ together hd hk H Γ a.val := by
  have ok := (live_parts hd hk H a (centre (H.U a.val.1.1))).1
  let m : Letters hd hk H := ⟨(a.val.1,z,a.val.2.2),live_at hd hk H hs z hz a _ ok⟩
  let r := representative hd hk H hs z hz a
  let p := priorTag hd hk H
  have he (u v : Letters hd hk H) : variation Γ p u v = charge hd hk H Γ u.val v.val := by
    rw [charge,dite_eq_left u.property,dite_eq_left v.property]
  have first : variation Γ p a m ≤ shellCharge hd hk H Γ (Gauge.root _) a.val := by
    rw [he]
    exact Gauge.le_root z a.val.2.1 (bareCharge hd hk H Γ a.val)
  have last : variation Γ p r m ≤ ∑ b, colourCharge hd hk H Γ b a.val.1 := by
    rw [he]
    change charge hd hk H Γ (a.val.1,z,none) (a.val.1,z,a.val.2.2) ≤ _
    cases a.val.2.2 with
    | none =>
      rw [charge_self]
      exact sum_nonneg fun _ _ => colour_nn _ _ _ _ _ _
    | some b =>
      refine le_trans (b:=colourCharge hd hk H Γ b a.val.1) ?_
        (single_le_sum (f:=fun i => colourCharge hd hk H Γ i a.val.1)
          (fun _ _ => colour_nn _ _ _ _ _ _) (mem_univ b))
      exact Gauge.le_root z a.val.1.1 (fun y =>
        charge hd hk H Γ (a.val.1,y,none) (a.val.1,y,some b))
  have mass : p.w a = supply hd (baseStars hk H) a.val := Stock.supply_eq hd _ _
  refine (mul_le_mul_of_nonneg_left ((variation_via Γ p a m r).trans (add_le_add first last))
    (p.nonneg a)).trans ?_
  rw [mass,mul_add]
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_right (edge_bounds hd hk H hs a.val ok).2
    ((variation_nn _ _ _ _).trans last)).trans_eq (by ring)

#print axioms representative_cost
end Response.ERLower.WordKernel

module

public import ERReverseSocket
@[expose] public section

/-! The anchor ratio compares unnormalised transition weights. A
live symbol makes the denominator positive, even for an arbitrarily
rare hard incoming letter. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

theorem live_bias (a : Letters hd hk H) (t : UnitInterval) :
    0 < bias hk H.ν H.U a.val t := by
  by_contra! h
  have zero (u : UnitInterval) : bias hk H.ν H.U a.val u = 0 := by
    have low := bias_nn hk H.ν H.U a.val u
    refine le_antisymm ?_ low
    refine le_trans (b:=2 * bias hk H.ν H.U a.val t) ?_ (by linarith)
    have nn : 0 ≤ compatible a.val.1.2 a.val.2.2 := by unfold compatible; split <;> norm_num
    unfold bias
    linarith only [mul_le_mul_of_nonneg_left (rate_twice hk (H.U a.val.2.1) a.val.2.2 u t)
      (mul_nonneg (H.ν.nonneg a.val.2.1) nn)]
  have he (j : FactoryPort l) :
      starRead hk H.ν H.U (H.build j.1) j.2 a.val (fun _ => 1) = 0 := by
    rw [branch_read]
    refine Eq.trans ?_ (raw_const H.ν H.U (n:=j.1.val) 0)
    apply congrArg (raw _ _)
    funext h u
    unfold branch
    split
    · have hz := zero (message hk u)
      unfold bias at hz
      rw [← mul_assoc,hz,zero_mul]
    rfl
  have eq := incident_mass hd hk H a.val
  rw [incident] at eq
  simp only [he,avg_const] at eq
  exact a.property.ne eq

theorem live_parts (a : Letters hd hk H) (t : UnitInterval) :
    compatible a.val.1.2 a.val.2.2 = 1 ∧
    0 < H.ν.w a.val.2.1 ∧ 0 < rate hk (H.U a.val.2.1) a.val.2.2 t := by
  have h := live_bias hd hk H a t
  unfold bias at h
  have one : compatible a.val.1.2 a.val.2.2 = 1 := by
    unfold compatible at *
    split at h
    · simp at h
    next hn => simp [hn]
  rw [one,one_mul] at h
  exact ⟨one,pos_of_mul_pos_left h (rate_nonneg hk _ _ _),
    pos_of_mul_pos_right h (H.ν.nonneg _)⟩

theorem choose_anchor (a b : Letters hd hk H) (same : a.val.1 = b.val.1)
    {δ : ℝ} (nn : 0 ≤ δ)
    (bound : ∀ x t, |rate hk (H.U a.val.2.1) a.val.2.2 x -
        (rate hk (H.U a.val.2.1) a.val.2.2 t / rate hk (H.U b.val.2.1) b.val.2.2 t) *
          rate hk (H.U b.val.2.1) b.val.2.2 x| ≤ δ * |x.val-t.val|) :
    ∃ c, Anchored hk H.ν H.U a.val b.val c (H.ν.w a.val.2.1 * δ) := by
  let t := centre (H.U a.val.1.1)
  obtain ⟨ha,wa,_⟩ := live_parts hd hk H a t
  obtain ⟨hb,wb,_⟩ := live_parts hd hk H b t
  let r := rate hk (H.U a.val.2.1) a.val.2.2 t / rate hk (H.U b.val.2.1) b.val.2.2 t
  refine ⟨(H.ν.w a.val.2.1 * r) / H.ν.w b.val.2.1,mul_nonneg wa.le nn,same,?_⟩
  intro x
  rw [bias,bias,ha,hb,one_mul,one_mul,← mul_assoc _ (H.ν.w b.val.2.1),
    div_mul_cancel₀ _ wb.ne',mul_assoc,← mul_sub,abs_mul,abs_of_pos wa,mul_assoc]
  exact mul_le_mul_of_nonneg_left (bound x t) wa.le

theorem anchor_bare (a b : Letters hd hk H) (same : a.val.1 = b.val.1)
    (letter : a.val.2.2 = b.val.2.2) :
    ∃ c, Anchored hk H.ν H.U a.val b.val c (H.ν.w a.val.2.1 *
      (88 * distortion (H.U a.val.2.1) (H.U b.val.2.1))) := by
  apply choose_anchor hd hk H a b same
    (mul_nonneg (by norm_num) (distortion_gap _ _).1)
  intro x t
  rw [letter,mul_right_comm (88:ℝ)]
  exact tilt_anchor hk _ _ _ x t (live_parts hd hk H b t).2.2

#print axioms anchor_bare
end Response.ERLower.WordKernel

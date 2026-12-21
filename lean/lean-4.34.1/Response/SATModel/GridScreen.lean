module

public import Response.SATModel.Ridge
@[expose] public section

/-!
# A single auxiliary law screens all pairs in the box

The segment in the theorem is the segment of *warning laws*.
Its two moments are read without any numerical derivative; the
column test is made at the exact response on the segment.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finset
open ER (Law UnitInterval)
open scoped RealInnerProductSpace

variable {d t : ℝ} {C R P Q : Law} {r : Ridge}

theorem spectrum_head (hp : Alive P) :
    moment P 1 = 1 - coord (spectrum P) 0 ∧
    moment P 2 = 1 - 2*coord (spectrum P) 0 + coord (spectrum P) 1 := by
  have h : Integrable (fun s : UnitInterval => s.val) P.toMeasure :=
    SAT.compact_int continuous_subtypeVal
  have h₂ : Integrable (fun s : UnitInterval => s.val^2) P.toMeasure :=
    SAT.compact_int (continuous_subtypeVal.pow 2)
  have h₃ : Integrable (fun s : UnitInterval => (2:ℝ)*s.val) P.toMeasure := h.const_mul _
  have h₄ : Integrable (fun s : UnitInterval => (1:ℝ)-2*s.val) P.toMeasure :=
    (integrable_const (1:ℝ)).sub h₃
  have hsq : (fun s : UnitInterval => (1-s.val)^(1+1)) =
      (fun s => (1-2*s.val) + s.val^2) := by funext s; ring
  rw [spectrum_coord hp,spectrum_coord hp,hsq,
    integral_add h₄ h₂,integral_sub (integrable_const 1) h₃,integral_const_mul]
  have ht : (∫ s : UnitInterval, (1-s.val) ∂P.toMeasure) =
      1 - ∫ s,s.val ∂P.toMeasure := by
    rw [integral_sub (integrable_const (1:ℝ)) h,integral_const,probReal_univ,one_smul]
  have hpow : (fun s : UnitInterval => (1-s.val)^(0+1:ℕ)) =
      (fun s => 1-s.val) := by funext s; exact pow_one _
  rw [hpow,ht]
  simp only [moment,pow_one,integral_const,probReal_univ,one_smul]
  constructor <;> ring

theorem moment_gate (hp : P ∈ Box) :
    moment (warning P) 1 ≤ 0.82 ∧ moment (warning P) 2 ≤ 0.713 := by
  have h := endpoints hp (r := (2,2672612650,2672628638)) (by decide +kernel)
  have hu : moment P 2 ≤ 0.268 := by norm_num at h; linarith
  have hh := mul_self_le_mul_self (moment_mem P 2).1 hu
  have hl := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 0.429) (grid_first hp).le
  rw [(spectrum_head (alive_warning hp.2.1)).1,(spectrum_head (alive_warning hp.2.1)).2,
    warning_coord hp.2.1,warning_coord hp.2.1,vector_coord hp.2.1,vector_coord hp.2.1]
  norm_num
  constructor <;> linarith

theorem blend_spectrum (hp : Alive P) (hq : Alive Q) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    spectrum (blend P Q t) = (1-t) • spectrum P + t • spectrum Q := by
  unfold spectrum
  rw [blend_apply ht,integral_add_measure (hp.letter.smul_measure ENNReal.ofReal_ne_top)
    (hq.letter.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ht.1,ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]

theorem blend_ball (hp : Alive P) (hq : Alive Q) (ht : t ∈ Set.Icc (0:ℝ) 1)
    {x : Space} {a : ℝ} (ha : ‖spectrum P - x‖ ≤ a) (hb : ‖spectrum Q - x‖ ≤ a) :
    ‖spectrum (blend P Q t)-x‖ ≤ a := by
  rw [blend_spectrum hp hq ht,show (1-t) • spectrum P + t • spectrum Q - x =
    (1-t) • (spectrum P - x) + t • (spectrum Q - x) from by
      simp only [smul_sub,sub_smul,one_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ht.1,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb ht.1)).trans_eq (by ring)

def Cloud (C : Law) : Prop :=
  ∀ P ∈ Box, ‖spectrum (warning P)-spectrum C‖ ≤ 0.0000011

def Fidelity (d : ℝ) (C R : Law) : Prop :=
  ‖spectrum (arm d C)-spectrum R‖ ≤ 0.00000000000002

theorem screen_from_face (hd : d ∈ Band) (hc : Alive C) (hr : Alive R)
    (hfit : r.Fit R) (hcloud : Cloud C) (he : Fidelity d C R) : Screen d := by
  intro P hp Q hq t ht
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have ha := alive_warning hp.2.1
  have hb := alive_warning hq.2.1
  have hu := ha.blend_on hb ht'
  have hh := blend_ball ha hb ht' (hcloud P hp) (hcloud Q hq)
  have hz := (arm_near hu hc (le_trans (by norm_num) hd.1)).trans
    (mul_le_mul hd.2 hh (norm_nonneg _) (by norm_num))
  have hm (j : ℕ) (b : ℝ) (h₁ : moment (warning P) j ≤ b) (h₂ : moment (warning Q) j ≤ b) :
      moment (blend (warning P) (warning Q) t) j ≤ b := by
    rw [moment_blend ht']
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'.2))
      (mul_le_mul_of_nonneg_left h₂ ht'.1)).trans_eq (by ring)
  apply hfit.low hr hu hd.1 (hm 1 _ (moment_gate hp).1 (moment_gate hq).1)
    (hm 2 _ (moment_gate hp).2 (moment_gate hq).2)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (spectrum (arm d C)) _).trans
    ((add_le_add hz he).trans (by norm_num))

#print axioms screen_from_face
end Response.SATModel.Field

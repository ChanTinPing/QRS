module

public import Response.SATModel.ShortTail
@[expose] public section

/-!
# Recover the two columns on the active face

The auxiliary law R need not be a Poisson arm. Its two columns are
translated into the same ordinary power coordinates that enter the
finite quadratic form. The coarse allowance 1e-10 per coordinate is
enough on the active face.
-/
noncomputable section
namespace Response.SATModel.Field
open Real Finset
open ER (Law)
open scoped RealInnerProductSpace

def assign (x : Space) (D : ℕ → ℝ) := ∑ i ∈ range 62, coord x i * D i

def ColumnPrice (R : Law) (p : Probe) (D : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, i < 62 →
    |canopy (tick i) (atom p) - coord (Packet.column R p) i / ((i:ℝ)+1) - D i| ≤ 0.0000000001

def NearArm (d : ℝ) (P R : Law) : Prop :=
  ‖spectrum (arm d P)-spectrum R‖ ≤ 0.0000071

variable {d : ℝ} {P R : Law} {x : Space} {p q : Probe} {D : ℕ → ℝ}

theorem small_coord (x : Space) {i : ℕ} (hi : i < 62) :
    |coord x i| ≤ 8 * ‖x‖ := by
  rw [coord,abs_mul,abs_of_nonneg (sqrt_nonneg _),←Real.norm_eq_abs,mul_comm]
  apply mul_le_mul _ (lp.norm_apply_le_norm (by norm_num) x i) (norm_nonneg _) (by norm_num)
  apply Real.sqrt_le_iff.mpr
  have h : (i:ℝ) ≤ 61 := by exact_mod_cast (show i ≤ 61 by omega)
  exact ⟨by norm_num,by linarith⟩

theorem ColumnPrice.bare (he : ColumnPrice R p D) (hx : Narrow 62 x) :
    |canopy x (atom p) - ⟪x,Packet.column R p⟫ - assign x D| ≤ 0.00000005 * ‖x‖ := by
  have ht : canopy x (atom p) = ∑ i ∈ range 62,coord x i * canopy (tick i) (atom p) := by
    conv_lhs => rw [← hx.fixed]
    simp only [cut,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  rw [ht,hx.inner,assign,←sum_sub_distrib,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range 62, 8 * ‖x‖ * 0.0000000001 := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sub,← mul_sub,abs_mul]
      exact mul_le_mul (small_coord x (mem_range.mp hi)) (he _ (mem_range.mp hi))
        (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      norm_num
      linarith only [norm_nonneg x]

theorem ColumnPrice.true_value (he : ColumnPrice R p D) (hp : Alive P) (hr : Alive R)
    (hd : 0 ≤ d) (hn : NearArm d P R) (hx : Narrow 62 x) :
    |(canopy-responseForm d P) x (atom p) - assign x D| ≤ 0.000041 * ‖x‖ := by
  have hs : responseForm d P x (atom p) = ⟪x,Packet.column (arm d P) p⟫ := by
    rw [Packet.column_test hp hd]
    exact (response_tested hp.1 hd).passive.symm _ _
  have hh : ‖Packet.column (arm d P) p - Packet.column R p‖ ≤ 0.00004095 := by
    have h₂ : √(2:ℝ) ≤ 1.42 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    refine (Packet.column_near (hp.compound hd) hr p).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num)) hn
      (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hz := (abs_real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg x))
  rw [inner_sub_right] at hz
  simp only [_root_.sub_apply,hs]
  rw [abs_le] at hz ⊢
  have hu := abs_le.mp (he.bare hx)
  constructor <;> linarith

theorem ColumnPrice.probe (he : ColumnPrice R p D) (hp : Alive P) (hr : Alive R)
    (hd : 0 ≤ d) (hn : NearArm d P R) (hk : Passive (canopy-responseForm d P))
    (hq : SmallProbe q) (hu : SmallProbe p) :
    |(canopy-responseForm d P) (atom q) (atom p) - assign (atom q) D| ≤ 0.000042 := by
  have hx : assign (cut 62 (atom q)) D = assign (atom q) D := by
    apply sum_congr rfl
    intro i hi
    rw [cut_coord,ite_eq_left (mem_range.mp hi)]
  have ha := (he.true_value hp hr hd hn (cut_narrow 62 (atom q))).trans
    (mul_le_mul_of_nonneg_left ((cut_norm _ _).trans hq.norm) (by norm_num))
  rw [hx] at ha
  have hb := (hk.abs (atom q-cut 62 (atom q)) (atom p)).trans
    (mul_le_mul hq.tail hu.norm (norm_nonneg _) (by norm_num))
  rw [map_sub,_root_.sub_apply] at hb
  exact (abs_sub_le _ _ _).trans ((add_le_add hb ha).trans (by norm_num))

#print axioms ColumnPrice.probe
end Response.SATModel.Field

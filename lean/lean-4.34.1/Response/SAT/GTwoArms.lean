module

public import Response.SAT.GTwoLists
public import Response.SAT.GDiscount
public import Response.SAT.GFlatCap
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
variable {a b D d p q : ℝ} {ρ : Law} {ν : ChannelLaw}

def ceilingFee (i : Bool) (p q : ℝ) :=
  five q + if i then 1.073*(five p-1-β*bump p q) else 0

def splitFee (D : ℝ) (i : Bool) (u : Input) :=
  ceilingFee i (side false u.1.val u.2.val D) (side true u.1.val u.2.val D) /
    base u.1.val u.2.val D

theorem side_bounds (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hD : D ∈ Set.Ioc (0:ℝ) 1) :
    side false a b D ∈ Set.Ico (0:ℝ) 1 ∧ side true a b D ∈ Set.Ico (0:ℝ) 1 ∧
    side false a b D + side true a b D ≤ 1 := by
  have he (o : Bool) : side o a b D ∈ Set.Ico (0:ℝ) 1 :=
    let h := (real_good ha hb hD o).mem
    ⟨sub_nonneg.mpr h.2,sub_lt_self _ h.1⟩
  refine ⟨he false,he true,?_⟩
  have hw := base_pos (Set.Ioc_subset_Icc_self ha) hb (Set.Ioc_subset_Icc_self hD)
  simp only [side,slope,right_eq]
  field_simp
  unfold left Green.model Green.Coeff.eval Green.plane base
  simp only [Bool.false_eq_true,ite_false,ite_true]
  linarith only [mul_pos (mul_pos ha.1 hb.1) hD.1]

theorem bump_nonneg (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q ≤ 1) : 0 ≤ bump p q := by
  have h₁ : 0 < 1-0.27*p := by linarith
  have h₂ : 0 < 1-0.27*q := by linarith
  have h₃ : 0 < 1-0.27*(p+q) := by linarith
  have h₄ : 0 < 2-0.27*(p+q) := by linarith
  rw [bump_eq hp hq hs]
  positivity

theorem five_chord {y : ℝ} (hy : y ∈ Set.Ico (0:ℝ) 1) : five y ≤ 1+0.9*y := by
  have hh (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) :
      lens t y ≤ 1+(lens t 1-1)*y := by
    have ht' := sub_pos.mpr ht.2
    have hw := sub_pos.mpr ((mul_le_of_le_one_right ht.1 hy.2.le).trans_lt ht.2)
    unfold lens
    rw [mul_one]
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg t) (mul_nonneg hy.1 (sub_nonneg.mpr hy.2.le))]
  apply le_trans (blend_order hh)
  unfold blend lens
  norm_num
  linarith only [hy.1]

theorem ceiling_bound (hp : p ∈ Set.Ico (0:ℝ) 1) (hq : q ∈ Set.Ico (0:ℝ) 1)
    (hs : p+q ≤ 1) (i : Bool) : ceilingFee i p q ∈ Set.Icc (0:ℝ) 1.97 := by
  have hq' := profile_five.bound _ hq
  have h₁ := (le_max_right _ _).trans (max_le_bump hp hq hs)
  have h₂ := mul_nonneg (show 0 ≤ β by unfold β; norm_num) (bump_nonneg hp.1 hq.1 hs)
  cases i <;> simp only [ceilingFee,ite_false,ite_true,Bool.false_eq_true,Set.mem_Icc] <;>
    constructor <;> linarith only [h₁,h₂,hq'.1,five_chord hp,five_chord hq,hq.1,hs]

theorem splitFee_bound (hD : D ∈ Set.Ioc (0:ℝ) 1) (i : Bool) :
    PieceBound (splitFee D i) := by
  constructor
  · have h (o : Bool) : Measurable (fun z : Input => side o z.1.val z.2.val D) := by
      cases o <;> simp only [side,slope,right,left,Green.model,Green.Coeff.eval,
        Green.plane,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
    have hh : Measurable (Function.uncurry (ceilingFee i)) := by
      unfold Function.uncurry ceilingFee five bump blend lens
      split <;> fun_prop
    exact (hh.comp ((h false).prodMk (h true))).div
      (show Measurable (fun z : Input => base z.1.val z.2.val D) by unfold base; fun_prop)
  intro z ha hb
  obtain ⟨hp,hq,hs⟩ := side_bounds ⟨ha,z.1.property.2⟩ ⟨hb,z.2.property.2⟩ hD
  have hu := ceiling_bound hp hq hs i
  have hw : z.2.val ≤ base z.1.val z.2.val D := le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr z.2.property.2)) hD.1.le)
  rw [splitFee, Real.norm_of_nonneg (div_nonneg hu.1 (hb.le.trans hw)),
    reciprocal, ← div_eq_mul_inv]
  exact div_le_div₀ (by norm_num) (hu.2.trans (by norm_num)) hb hw

theorem field_split (hD : D ∈ Set.Ioc (0:ℝ) 1) (z : Input × Input)
    (ha : 0 < z.1.1.val) (hb : 0 < z.2.1.val) :
    0 ≤ field five D z ∧ field five D z ≤ SplitBill (splitFee D) z := by
  obtain ⟨hp,hq,hs⟩ := side_bounds ⟨ha,z.1.1.property.2⟩ ⟨hb,z.2.1.property.2⟩ hD
  have hw := base_pos z.1.1.property ⟨hb,z.2.1.property.2⟩ (Set.Ioc_subset_Icc_self hD)
  have hb' := sub_nonneg.mpr (sqrt_le_one.mpr z.2.2.property.2)
  let t := √(z.1.2.val*z.2.2.val)/base z.1.1.val z.2.1.val D
  have ht : 0 ≤ t := div_nonneg (sqrt_nonneg _) hw.le
  have hu := zero_le_one.trans (profile_five.bound _ hq).1
  have hv := max_le_bump hp hq hs
  constructor
  · exact mul_nonneg ht (add_nonneg hu (mul_nonneg
      (mul_nonneg (by norm_num) hb') (le_max_right _ _)))
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hv (mul_nonneg
      (show (0:ℝ) ≤ 1.073 by norm_num) hb'))) ht) ?_
  apply le_of_eq
  simp only [sqrt_mul z.1.2.property.1,SplitBill,armCharge,splitFee,ceilingFee,portion,excess,
    ite_true,Bool.false_eq_true,ite_false]
  have hh := sq_sqrt z.2.2.property.1
  generalize z.1.2.val = A
  generalize z.2.2.val = B at hh ⊢
  generalize √B = b at hh ⊢
  rw [← hh]
  ring


theorem field_flat (hD : D ∈ Set.Ioc (0:ℝ) 1) (z : Input × Input)
    (ha : 0 < z.1.1.val) (hb : 0 < z.2.1.val) :
    field five D z ≤ 1.97*((4+sqPrice z)/4) := by
  obtain ⟨hp,hq,_⟩ := side_bounds ⟨ha,z.1.1.property.2⟩ ⟨hb,z.2.1.property.2⟩ hD
  have hp' := profile_five.bound _ hp
  have hq' := profile_five.bound _ hq
  have hu {p q : ℝ} (hp : p ∈ Set.Icc (1:ℝ) 1.9) (hq : q ∈ Set.Icc (1:ℝ) 1.9) :
      q + 1.073*(1-√z.2.2.val)*max (p-q) 0 ≤ 1.97 := by
    have hc := mul_le_mul_of_nonneg_right (sub_le_self 1 (sqrt_nonneg z.2.2.val))
      (le_max_right (p-q) 0)
    rcases le_total (p-q) 0 with h|h
    · rw [max_eq_right h]; linarith only [hq.2]
    rw [max_eq_left h] at hc ⊢
    linarith only [hc,hp.2,hq.1]
  let u := √(z.1.2.val*z.2.2.val)
  have h0 : 0 ≤ u := sqrt_nonneg _
  have hw : z.2.1.val ≤ base z.1.1.val z.2.1.val D := le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr z.2.1.property.2)) hD.1.le)
  have hx : (u / z.2.1.val)^2 = sqPrice z := by
    change (u / z.2.1.val)^2 = z.1.2.val*z.2.2.val*(z.2.1.val⁻¹)^2
    rw [div_eq_mul_inv,mul_pow,sq_sqrt (mul_nonneg z.1.2.property.1 z.2.2.property.1)]
  simp only [field]
  rw [mul_comm]
  apply mul_le_mul (hu hp' hq') _ (div_nonneg h0 (hb.le.trans hw)) (by norm_num)
  apply le_trans (div_le_div_of_nonneg_left h0 hb hw)
  rw [← hx]
  linarith only [sq_nonneg (u/z.2.1.val - 2)]

theorem flat_bound (hr : Regular ρ) (hn : Calibrated ρ ν)
    (hc : (∫ x, (1-x.val)⁻¹ ∂(scalar d ρ).toMeasure) ≤ 5)
    (hD : D ∈ Set.Ioc (0:ℝ) 1) :
    (∫ s, field five D s ∂coupled (armPair d ν) (armPair d ν)) ≤ 1.97*2.25 := by
  have hs := (hn.arm d).safe (hr.safe_arm d)
  have hi := sq_price_integrable (hn.arm d) (hr.safe_arm d)
  have hl : ∀ᵐ z ∂coupled (armPair d ν) (armPair d ν),
      0 < z.1.1.val ∧ 0 < z.2.1.val :=
    (Measure.quasiMeasurePreserving_fst.ae hs.1).and (Measure.quasiMeasurePreserving_snd.ae hs.1)
  apply le_trans (b := ∫ z, 1.97*((4+sqPrice z)/4) ∂coupled (armPair d ν) (armPair d ν))
  · apply integral_mono_of_nonneg _ ((((integrable_const _).add hi).div_const _).const_mul _)
    · exact hl.mono fun z h => field_flat hD z h.1 h.2
    exact hl.mono fun z h => (field_split hD z h.1 h.2).1
  rw [integral_const_mul,integral_div,integral_add (integrable_const _) hi,
    integral_const,probReal_univ,one_smul]
  linarith only [(sq_price hr hn d).trans hc]

/-- Scalar two-list test in the Lean arm order. The first coordinate of
a pair of scales is applied on the D arm, the second on the discounted arm. -/
def ArmRows (ρ : Law) (d : ℝ) (ν : ChannelLaw) (h : ℝ → ℝ) :=
  ∀ D ∈ Set.Ioc (0:ℝ) 1,
    let F := fun i => panelCost (armPrior d ρ).toMeasure (splitFee D i)
    let T := exp (kappa d ν / 2)-1
    2*d*(1.97*2.25) ≤ 1.954*h (1-D) ∨ ∃ x y : ℝ,
      (∀ r : UnitInterval, 0 < r.val → F false (r,fullValue) + F true (fullValue,r) ≤ x) ∧
      (∀ z : Input, 0 < z.1.val → 0 < z.2.val → F true z ≤ y) ∧
      2*d*(F false (fullValue,fullValue) + (T*x + T^2*y)) ≤ 1.954*h (1-D)

theorem ArmRows.rows {h : ℝ → ℝ} (hd : 0 ≤ d) (hr : Regular ρ) (hn : Calibrated ρ ν)
    (hcap : (∫ x, (1-x.val)⁻¹ ∂(scalar d ρ).toMeasure) ≤ 5)
    (hc : ArmRows ρ d ν h) : Rows (armPair d ν) d five h := by
  intro D hD
  rcases hc D hD with hsmall|⟨x,y,hx,hy,hz⟩
  · exact (mul_le_mul_of_nonneg_left (flat_bound hr hn hcap hD)
      (by positivity : 0 ≤ 2*d)).trans hsmall
  exact (mul_le_mul_of_nonneg_left (split_price hd hr hn (splitFee_bound hD)
    (field_split hD) hx hy) (by positivity : 0 ≤ 2*d)).trans hz

theorem priced_lists {cap : ℕ → ℝ} {k : ℕ} (hd : 0 ≤ d)
    (hr : Regular ρ) (hn : Calibrated ρ ν) (h : Shape.Four ρ) (ht : Green.Tested d ρ)
    (hp : ∀ i < k, 0 < cap i) (hu : ∀ i < k, Green.coeffs ρ i ≤ cap i)
    (hcap : (∫ x, (1-x.val)⁻¹ ∂(scalar d ρ).toMeasure) ≤ 5)
    (hf : ArmRows ρ d ν (poly cap k)) :
    Reflection.Prices d (End.full ρ) ν :=
  priced hd hr hn h ht hp hu (hf.rows hd hr hn hcap)

end Response.SAT.Frame
#print axioms Response.SAT.Frame.flat_bound
#print axioms Response.SAT.Frame.ArmRows.rows
#print axioms Response.SAT.Frame.priced_lists

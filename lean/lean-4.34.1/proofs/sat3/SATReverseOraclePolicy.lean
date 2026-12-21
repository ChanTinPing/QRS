module

public import SATReverseFrameWeight
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {d : ℕ} {A : Type} [MeasurableSpace A]

abbrev Place (d : ℕ) := Shape d × Bool × Bool
abbrev Policy (d : ℕ) (A : Type) := Place d → A → UnitInterval

def panelTag (z : Surface d) : Place d := (z.1,z.2.1)
def bits (z : Surface d) : Bool × Bool := z.2.2

def power (j : ℕ) (t : Shape d) :=
  ((finiteShapeField d t.1).val*(finiteShapeField d t.2).val)^j

theorem power_mem (j : ℕ) (t : Shape d) : power j t ∈ Icc 0 1 := by
  have h := mul_unitInterval (finiteShapeField d t.1).property (finiteShapeField d t.2).property
  exact ⟨pow_nonneg h.1 _,pow_le_one₀ h.1 h.2⟩

def response (n j : ℕ) (R : Family d A) (a : Policy d A) (z : Surface d) :=
  power j z.1 * pay n ((bits z).1 && (bits z).2) (R (panelTag z) (bits z).1 (bits z).2) (a (panelTag z))

def witness (n j : ℕ) (R : Family d A) (a : Policy d A) (i : Fin 3) :=
  ∫ w,keepTilt d (ink d w i) * response n j R a (face i (ink d w)) ∂actualClauseSignedWordBase

def bid (n j : ℕ) (R : Family d A) (a : Policy d A) (p : Arena) :=
  trial n (finiteShapeField d (frame d p).1.1) (finiteShapeField d (frame d p).1.2) (R (frame d p)) (a (frame d p)) *
    power j (frame d p).1

set_option maxHeartbeats 550000 in
theorem bid_meas (n j : ℕ) (R : Family d A) (a : Policy d A) : Measurable (bid n j R a) :=
  (measurable_of_countable (fun z : Place d=>
    trial n (finiteShapeField d z.1.1) (finiteShapeField d z.1.2) (R z) (a z)*power j z.1)).comp (frame_meas d)

theorem blend_linear {f g : Bool→Bool→ℝ} (x y : UnitInterval)
    (a : ℝ) (h : ∀ u v, f u v = a*g u v) :
    pairBlend x y f = pairBlend x y g*a := by
  simp only [pairBlend,blend,h]
  ring

variable (R : Family d A) [∀ z i k,IsProbabilityMeasure (R z i k)]

theorem response_abs (n j : ℕ) (a : Policy d A) (z : Surface d) :
    |response n j R a z| ≤ (n:ℝ)+1 := by
  rw [response,abs_mul,abs_of_nonneg (power_mem j z.1).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (power_mem j z.1).2).trans (pay_abs _ _ _ _)

theorem witness_gap (n j : ℕ) (a : Policy d A) (i : Fin 3) :
    |witness n j R a i - ∫ p,bid n j R a p ∂fields| ≤
      ((n:ℝ)+1)*residualBill d + 2*((n:ℝ)+1)*(meanGap d+meanGap d) := by
  have h := weighted_wave i (response_abs R n j a)
  refine (abs_sub_le _ _ _).trans (add_le_add h ?_)
  let x := fun t : Arena=>t.1.1
  let y := fun t : Arena=>t.1.2
  have hm : MeasurePreserving Prod.fst fields (wholeBareLaw.prod wholeBareLaw) :=
    measurePreserving_fst (μ:=wholeBareLaw.prod wholeBareLaw) (ν:=signPair)
  have hx : MeasurePreserving x fields wholeBareLaw := measurePreserving_fst.comp hm
  have hy : MeasurePreserving y fields wholeBareLaw := measurePreserving_snd.comp hm
  have hi : Integrable (wave (response n j R a)) fields :=
    Integrable.of_bound (wave_meas _).aestronglyMeasurable ((n:ℝ)+1)
      (.of_forall fun z=>by rw [Real.norm_eq_abs];unfold wave pairBlend; apply blend_abs; intro i'; apply blend_abs; intro j'; exact response_abs _ _ _ _ _)
  have hj : Integrable (bid n j R a) fields := by
    refine Integrable.of_bound (bid_meas _ _ _ _).aestronglyMeasurable ((n:ℝ)+1) (.of_forall fun p=>?_)
    rw [Real.norm_eq_abs,bid,abs_mul,abs_of_nonneg (power_mem j _).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (power_mem j _).2).trans (trial_abs _ _ _ _ _)
  have ix : Integrable (fun t=>priorGap d (x t)) fields :=
    (integrable_map_measure (gap_meas d).aestronglyMeasurable hx.measurable.aemeasurable).mp
      (hx.map_eq.symm ▸ gap_int d)
  have iy : Integrable (fun t=>priorGap d (y t)) fields :=
    (integrable_map_measure (gap_meas d).aestronglyMeasurable hy.measurable.aemeasurable).mp
      (hy.map_eq.symm ▸ gap_int d)
  have he : (∫ t,priorGap d (x t)+priorGap d (y t) ∂fields) = meanGap d+meanGap d := by
    rw [integral_add ix iy,←integral_map hx.measurable.aemeasurable (gap_meas d).aestronglyMeasurable,
      ←integral_map hy.measurable.aemeasurable (gap_meas d).aestronglyMeasurable,hx.map_eq,hy.map_eq];rfl
  rw [←integral_sub hi hj,←Real.norm_eq_abs,←he,←integral_const_mul]
  refine norm_integral_le_of_norm_le ((ix.add iy).const_mul _) (.of_forall fun t=>?_)
  have hw : wave (response n j R a) t =
      trial n (x t 0) (y t 0) (R (frame d t)) (a (frame d t))*power j (frame d t).1 :=
    blend_linear _ _ _ (fun _ _=>rfl)
  rw [Real.norm_eq_abs,hw,bid,←sub_mul,abs_mul,abs_of_nonneg (power_mem j _).1,abs_sub_comm]
  exact (mul_le_of_le_one_right (abs_nonneg _) (power_mem j _).2).trans (trial_gap _ _ _ _ _ _ _)

#print axioms witness_gap
end Response.SATModel.ReverseReport.Cavity

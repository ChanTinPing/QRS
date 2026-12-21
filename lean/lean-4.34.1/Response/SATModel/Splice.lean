module

public import Response.SATModel.Probe
@[expose] public section

/-!
# Two half fields give the full marked arm

The cross in the Gram pairing joins the first coordinate of either field
with the second coordinate of the other field. This is a rearrangement of
four independent coordinates, not an independence assumption on the outputs.
-/

noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finset
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)

section Rearrange
variable {Ω : Type} [MeasurableSpace Ω]
theorem transpose_inner (μ : Measure Ω) [SFinite μ] :
    MeasurePreserving (fun p : (Ω × Ω) × (Ω × Ω) => ((p.1.1,p.2.2),(p.1.2,p.2.1)))
      ((μ.prod μ).prod (μ.prod μ)) ((μ.prod μ).prod (μ.prod μ)) := by
  let h := MeasurePreserving.id μ
  have h1 := measurePreserving_prodAssoc μ μ (μ.prod μ)
  have h2 := Measure.measurePreserving_swap (μ := μ) (ν := μ.prod μ)
  have h3 := Measure.measurePreserving_swap (μ := μ) (ν := μ)
  have h4 := measurePreserving_prodAssoc μ μ μ
  exact ((h.prod h).prod h3).comp <| (MeasurePreserving.symm _ h1).comp ((h.prod (h4.comp
    ((h3.prod h).comp h2))).comp h1)

end Rearrange

def splice (u v : Input) : Input := step u v.swap
abbrev fullField (d : ℝ) (P : Law) := independent (arm d P) (arm d P)

theorem splice_law {d : ℝ} (hd : 0 ≤ d) (P : Law) :
    MeasurePreserving (Function.uncurry splice)
      ((halfField d P).prod (halfField d P)) (fullField d P) := by
  let μ := (arm (d/2) P).toMeasure
  have ht : MeasurePreserving (Function.uncurry SAT.mult) (μ.prod μ)
      (arm d P).toMeasure := by
    constructor
    · exact SAT.mult_cont.measurable
    · have ha := arm_add (d := d/2) (d' := d/2) (by positivity) (by positivity) P
      rw [add_halves] at ha
      exact congrArg ProbabilityMeasure.toMeasure ha
  exact (ht.prod ht).comp (transpose_inner μ)

theorem cost_splice (u v p q : Input) :
    cost 1 (step u p) (step v q) = cost 1 (step (splice u v) p) q := by
  unfold cost
  congr 2
  simp only [splice,step,SAT.mult,join,Prod.swap]
  ring


def obs (t : UnitInterval) (u : Input) :=
  -log (1 - (1-t.val) * (SAT.report u.1 u.2).val)

theorem obs_gap (t : UnitInterval) (u : Input) :
    t.val ≤ 1 - (1-t.val) * (SAT.report u.1 u.2).val := by
  linarith only [mul_le_of_le_one_right (sub_nonneg.mpr t.property.2)
    (SAT.report u.1 u.2).property.2]

theorem obs_size {t : UnitInterval} (ht : 0 < t.val) (u : Input) :
    ‖obs t u‖ ≤ -log t.val := by
  have hl := obs_gap t u
  have h := ht.trans_le hl
  have hh := sub_le_self (1 : ℝ) (mul_nonneg (sub_nonneg.mpr t.property.2)
    (SAT.report u.1 u.2).property.1)
  unfold obs
  rw [norm_of_nonneg (neg_nonneg.mpr (log_nonpos h.le hh))]
  exact neg_le_neg (log_le_log ht hl)

theorem cost_plus {t : UnitInterval} {u : Input} (ht : 0 < t.val) (hu : Pos u) :
    cost 1 u (t,fullValue) = -log (W u.1.val u.2.val) + obs t u := by
  have hw := SAT.W_pos hu.1 hu.2.le u.2.property.2
  have hj : join 1 u (t,fullValue) = W u.1.val u.2.val *
      (1 - (1-t.val) * (SAT.report u.1 u.2).val) := by
    change join 1 u (t,fullValue) = W u.1.val u.2.val *
      (1 - (1-t.val) * update u.1.val u.2.val)
    rw [mul_sub,mul_left_comm (W _ _) (1-t.val),SAT.cancel u.1.property hu.2.le]
    simp only [join,W,SAT.force,fullValue]
    ring
  rw [cost,hj,log_mul hw.ne' (ht.trans_le (obs_gap t u)).ne',obs]
  ring

theorem cost_minus {t : UnitInterval} {u : Input} (ht : 0 < t.val) (hu : Pos u) :
    cost 1 u (fullValue,t) = -log (W u.1.val u.2.val) + obs t u.swap := by
  have hh : Pos u.swap := ⟨hu.2,hu.1⟩
  have hm : cost 1 u (fullValue,t) = cost 1 u.swap (t,fullValue) := by
    unfold cost; congr 2; simp only [join,Prod.swap]; ring
  rw [hm,cost_plus ht hh]
  simp only [Prod.swap]
  rw [show W u.2.val u.1.val = W u.1.val u.2.val by unfold W; ring]

theorem obs_pair {t : UnitInterval} {u : Input} (ht : 0 < t.val) (hu : Pos u) :
    (∑ j, weight j * cost 1 u (axes t j)) = obs t u + obs t u.swap := by
  have hz : cost 1 u (fullValue,fullValue) = -log (W u.1.val u.2.val) := by
    simp [cost,join,W,fullValue]
  simp [weight,axes,Fin.sum_univ_three,cost_plus ht hu,cost_minus ht hu,hz]
  ring


def left (s : UnitInterval) (u : Input) := (SAT.mult s u.1, u.2)
def right (s : UnitInterval) (u : Input) := (u.1, SAT.mult s u.2)

def changeObs (s t : UnitInterval) (u : Input) :=
  obs t (left s u) + obs t (right s u) - 2 * obs t u

theorem step_axes (s : UnitInterval) (u : Input) :
    step u (s,fullValue) = left s u ∧
    step u (fullValue,s) = right s u ∧
    step u (fullValue,fullValue) = u := by
  refine ⟨?_,?_,?_⟩ <;> ext <;> simp [step,left,right,SAT.mult,fullValue,mul_comm]

theorem splice_response {s t : UnitInterval} {u v : Input}
    (hs : 0 < s.val) (ht : 0 < t.val) (hu : Pos u) (hv : Pos v) :
    response u v s t =
    (changeObs s t (splice u v) + changeObs s t (splice u v).swap) / 2 := by
  let a := splice u v
  have ha : Pos a := hu.step (show Pos v.swap from ⟨hv.2,hv.1⟩)
  have hb (i : Fin 3) := obs_pair ht (ha.step (axes_pos hs i))
  have h (i : Fin 3) : (∑ j, weight i * weight j *
        cost 1 (step u (axes s i)) (step v (axes t j))) =
      weight i * (obs t (step a (axes s i)) + obs t (step a (axes s i)).swap) := by
    rw [← hb i, mul_sum]
    simp only [cost_splice,mul_assoc,a]
  unfold response stencil
  simp_rw [h]
  obtain ⟨h1,h2,h3⟩ := step_axes s a
  change _ = (changeObs s t a + changeObs s t a.swap) / 2
  simp [Fin.sum_univ_three,axes,weight,h1,h2,h3,changeObs]
  simp only [left,right,Prod.swap]
  ring


theorem obs_int {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {t : UnitInterval} (ht : 0 < t.val) {g : X → Input} (hg : Measurable g) :
    Integrable (fun x => obs t (g x)) μ := by
  have hm : Measurable (fun x => (SAT.report (g x).1 (g x).2).val) :=
    measurable_subtypeVal.comp (SAT.report_meas.comp hg)
  apply (integrable_const (-log t.val)).mono' _ (Filter.Eventually.of_forall fun x => obs_size ht _)
  exact (measurable_const.sub (measurable_const.mul hm)).log.neg.aestronglyMeasurable

theorem change_int {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {t : UnitInterval} (s : UnitInterval) (ht : 0 < t.val) {g : X → Input} (hg : Measurable g) :
    Integrable (fun x => changeObs s t (g x)) μ := by
  have hl : Measurable (fun x => left s (g x)) := by unfold left SAT.mult; fun_prop
  have hr : Measurable (fun x => right s (g x)) := by unfold right SAT.mult; fun_prop
  exact ((obs_int ht hl).add (obs_int ht hr)).sub ((obs_int ht hg).const_mul 2)

variable {P : Law} {d : ℝ} {s t : UnitInterval}

def entry (d : ℝ) (P : Law) (s t : UnitInterval) :=
  ∫ u, changeObs s t u ∂fullField d P

theorem full_entry (hp : ∀ᵐ z ∂P.toMeasure, 0 < z.val) (hd : 0 ≤ d)
    (hs : 0 < s.val) (ht : 0 < t.val) :
    Integrable (fun p : Input × Input => response p.1 p.2 s t)
      ((halfField d P).prod (halfField d P)) ∧
    (∫ p : Input × Input, response p.1 p.2 s t
      ∂(halfField d P).prod (halfField d P)) = entry d P s t := by
  let f := fun p => (changeObs s t p + changeObs s t p.swap) / 2
  have h1 : Integrable (changeObs s t) (fullField d P) := change_int s ht measurable_id
  have h2 : Integrable (fun p => changeObs s t p.swap) (fullField d P) :=
    change_int s ht measurable_swap
  have hi : Integrable f (fullField d P) := (h1.add h2).div_const 2
  have hsp := splice_law hd P
  have he : (fun p : Input × Input => response p.1 p.2 s t) =ᵐ[(halfField d P).prod (halfField d P)]
      f ∘ (Function.uncurry splice) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (half_pos hp d),
      Measure.quasiMeasurePreserving_snd.ae (half_pos hp d)] with p hx hy
    exact splice_response hs ht hx hy
  have hs' := hi.aestronglyMeasurable
  constructor
  · exact ((hsp.integrable_comp hs').mpr hi).congr he.symm
  rw [integral_congr_ae he]
  have hm := integral_map hsp.measurable.aemeasurable (f := f) (by rw [hsp.map_eq]; exact hs')
  rw [hsp.map_eq] at hm
  change (∫ p, f (Function.uncurry splice p) ∂(halfField d P).prod (halfField d P)) = _
  rw [← hm]
  dsimp [f]
  rw [integral_div, integral_add h1 h2]
  have hv : (∫ p, changeObs s t p.swap ∂fullField d P) = entry d P s t :=
    integral_prod_swap (changeObs s t)
  rw [hv,entry]
  ring


variable {ι : Type} [Fintype ι]

theorem full_quad (hp : ∀ᵐ z ∂P.toMeasure, 0 < z.val) (hd : 0 ≤ d)
    (v : ι → ℝ) {a : ι → UnitInterval} (ha : ∀ i, 0 < (a i).val) :
    (∫ u, ∫ w, quad v (fun i j => response u w (a i) (a j))
      ∂halfField d P ∂halfField d P) = quad v (fun i j => entry d P (a i) (a j)) := by
  let G := fun (p : Input × Input) i j => v i * v j * response p.1 p.2 (a i) (a j)
  have hi (i j : ι) : Integrable (fun p => G p i j) ((halfField d P).prod (halfField d P)) :=
    (full_entry hp hd (ha i) (ha j)).1.const_mul _
  have hi' (i : ι) : Integrable (fun p => ∑ j, G p i j) ((halfField d P).prod (halfField d P)) :=
    integrable_finsetSum _ (fun j _ => hi i j)
  have h := integral_prod (fun p => ∑ i, ∑ j, G p i j)
    (integrable_finsetSum _ (fun i _ => hi' i))
  refine h.symm.trans ?_
  rw [integral_finsetSum _ (fun i _ => hi' i)]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply sum_congr rfl
  intro j _
  dsimp only [G]
  rw [integral_const_mul,(full_entry hp hd (ha i) (ha j)).2]

theorem entry_pos (hp : ∀ᵐ z ∂P.toMeasure, 0 < z.val) (hd : 0 ≤ d)
    (v : ι → ℝ) {a : ι → UnitInterval} (ha : ∀ i, 0 < (a i).val) :
    0 ≤ quad v (fun i j => entry d P (a i) (a j)) := by
  have hx : ∀ i, Pos (tests a i) := fun i => axes_pos (ha i.1) i.2
  have h := (averaged (signed_zero v) hx (half_pos hp d)).1
  have he (u w : Input) : cross (signed v) (tests a) u w =
      2 * quad v (fun i j => response u w (a i) (a j)) :=
    stencil_quad v a (fun p q => cost 1 (step u p) (step w q))
  simp only [he,integral_const_mul] at h
  rw [← full_quad hp hd v ha]
  exact nonneg_of_mul_nonneg_right h (by norm_num)

theorem entry_upper (hp : ∀ᵐ z ∂P.toMeasure, 0 < z.val) (hd : 6.4 ≤ d)
    (h₁ : moment P 1 ≤ 0.82) (h₂ : moment P 2 ≤ 0.713)
    (v : ι → ℝ) {a : ι → UnitInterval} (ha : ∀ i, 0 < (a i).val) :
    quad v (fun i j => entry d P (a i) (a j)) ≤ quad v (fun i j => ceiling (a i) (a j)) := by
  rw [← full_quad hp (le_trans (by norm_num) hd) v ha]
  exact probe_envelope v ha hp hd h₁ h₂

theorem entry_symm (hp : ∀ᵐ z ∂P.toMeasure, 0 < z.val) (hd : 0 ≤ d)
    (hs : 0 < s.val) (ht : 0 < t.val) :
    entry d P s t = entry d P t s := by
  have hh (u v : Input) : response u v s t = response v u t s := by
    unfold response stencil
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp only
    rw [cost_symm,mul_comm (weight j) (weight i)]
  rw [← (full_entry hp hd hs ht).2,← (full_entry hp hd ht hs).2]
  simp_rw [hh]
  exact integral_prod_swap (fun p : Input × Input => response p.1 p.2 t s)

theorem ceiling_symm (s t : UnitInterval) : ceiling s t = ceiling t s := by
  unfold ceiling hitCost evenCost linearCost
  ring_nf

#print axioms full_entry
#print axioms entry_pos
#print axioms entry_upper
end Response.SATModel.Field

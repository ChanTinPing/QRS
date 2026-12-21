module

public import Response.SATModel.Testing
@[expose] public section

/-!
# Fixed spectator and replacement of two independent arms

An arbitrary shift is held fixed throughout one use of the one-arm test,
even if that shift was sampled from the other arm. No coupling of
arm values or of their logarithms is required.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finsupp Finset
open ER (Law UnitInterval)
open SAT (Input fullValue independent)
open scoped RealInnerProductSpace
namespace Packet

theorem place_assoc (u v w : Spot) :
    place u (place v w) = place (place u v) w := by
  apply Subtype.ext
  ext <;> simp [place,step,SAT.mult,mul_assoc]

theorem sided (u : Spot) (p : Probe) :
    G (dot u) (spoke true p) = obs p.val u.val ∧
    G (dot u) (spoke false p) = obs p.val u.val.swap := by
  have he : cost 1 u.val base.val = -log (SAT.W u.val.1.val u.val.2.val) := by
    simp [cost,join,base,fullValue,SAT.W]
  simp only [spoke,map_sub,G_dot,he]
  change cost 1 u.val (p.val,fullValue) - _ = _ ∧
    cost 1 u.val (fullValue,p.val) - _ = _
  rw [cost_plus p.property u.property,cost_minus p.property u.property]
  exact ⟨by ring,by ring⟩

def view (x : Sample) (u : Input) := ∑ p ∈ x.support, x p * obs p.val u
def duet (x : Sample) (u : Input) := view x u + view x u.swap

theorem G_view (x : Sample) (u : Spot) : G (dot u) (ray true x) = view x u.val := by
  simp only [ray,linearCombination_apply,Finsupp.sum,map_sum,map_smul,smul_eq_mul,
    (sided u _).1,view]

theorem G_duet (x : Sample) (u : Spot) : G (dot u) (both x) = duet x u.val := by
  simp only [both,linearCombination_apply,Finsupp.sum,map_sum,map_smul,smul_eq_mul,pair,
    map_add,(sided u _).1,(sided u _).2,duet,view,mul_add,sum_add_distrib]

theorem int_view {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → Input} (hf : Measurable f) (x : Sample) :
    Integrable (fun p => view x (f p)) μ :=
  integrable_finsetSum _ (fun p _ => (obs_int p.property hf).const_mul (x p))

theorem int_duet {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → Input} (hf : Measurable f) (x : Sample) :
    Integrable (fun p => duet x (f p)) μ :=
  (int_view hf x).add (int_view (measurable_swap.comp hf) x)

theorem step_meas (u : Input) : Measurable (step u) := by unfold step SAT.mult; fun_prop

variable {P Q R : Law} {f : Input → ℝ} {u : Spot} {y : Bag} {B : ℝ}

theorem law_left (hp : Alive P) (hq : Alive Q) (hr : Alive R)
    (hy : count y = 0) (hB : 0 ≤ B) (hb : G y y ≤ B^2)
    (he : ∀ v : Spot, f v.val = G (dot (place u v)) y)
    (hi : ∀ P Q, Integrable f (independent P Q)) :
    |(∫ v,f v ∂independent P R) - ∫ v,f v ∂independent Q R| ≤ B * ‖spectrum P-spectrum Q‖ := by
  unfold independent
  rw [integral_prod_symm f (hi P R), integral_prod_symm f (hi Q R),
    ← integral_sub (hi P R).integral_prod_right (hi Q R).integral_prod_right,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := B * ‖spectrum P-spectrum Q‖) ?_).trans_eq
    (by simp)
  filter_upwards [hr.1] with r hr'
  rw [Real.norm_eq_abs]
  refine axis_laws (place u (wall false ⟨r,hr'⟩)) true hy hB hb hp hq
    (f:=fun s => f (s,r)) ?_
  intro s
  rw [← place_assoc,← he]
  simp [place,wall,step,SAT.mult,fullValue]

theorem law_right (hp : Alive P) (hq : Alive Q) (hr : Alive R)
    (hy : count y = 0) (hB : 0 ≤ B) (hb : G y y ≤ B^2)
    (he : ∀ v : Spot, f v.val = G (dot (place u v)) y)
    (hi : ∀ P Q, Integrable f (independent P Q)) :
    |(∫ v,f v ∂independent R P) - ∫ v,f v ∂independent R Q| ≤ B * ‖spectrum P-spectrum Q‖ := by
  unfold independent
  rw [integral_prod f (hi R P), integral_prod f (hi R Q),
    ← integral_sub (hi R P).integral_prod_left (hi R Q).integral_prod_left,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := B * ‖spectrum P-spectrum Q‖) ?_).trans_eq
    (by simp)
  filter_upwards [hr.1] with r hr'
  rw [Real.norm_eq_abs]
  refine axis_laws (place u (wall true ⟨r,hr'⟩)) false hy hB hb hp hq
    (f:=fun s => f (r,s)) ?_
  intro s
  rw [← place_assoc,← he]
  simp [place,wall,step,SAT.mult,fullValue]

def collect (P : Law) (f : Input → ℝ) := ∫ v,f v ∂independent P P

theorem law_pair (hp : Alive P) (hq : Alive Q) (x : Sample) (u : Spot) :
    |collect P (fun v => duet x (step u.val v)) - collect Q (fun v => duet x (step u.val v))| ≤
      2 * (√2 * ‖Bridge.combine atom x‖ * ‖spectrum P-spectrum Q‖) := by
  let f := fun v => duet x (step u.val v)
  have he (v : Spot) : f v.val = G (dot (place u v)) (both x) := (G_duet x (place u v)).symm
  have hi (P Q : Law) : Integrable f (independent P Q) := int_duet (step_meas u.val) x
  have hb : G (both x) (both x) ≤ (√2 * ‖Bridge.combine atom x‖)^2 := by
    rw [both_size,mul_pow,Real.sq_sqrt (by norm_num)]
  rw [two_mul]
  unfold collect
  exact (abs_sub_le _ (∫ v,f v ∂independent Q P) _).trans (add_le_add
    (law_left hp hq hp (both_zero x) (by positivity) hb he hi)
    (law_right hp hq hq (both_zero x) (by positivity) hb he hi))

#print axioms law_pair
end Packet
end Response.SATModel.Field

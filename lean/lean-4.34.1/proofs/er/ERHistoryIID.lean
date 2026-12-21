module

public import ERHistoryCentres
public import Response.ERLower.ObservationPrice
@[expose] public section

/-! Iid tests of the finite table of means. A second identity measures
the full coordinatewise cost of replacing true inputs by these means
without changing any of the chosen histories. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Real Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical Topology

variable {l n : ℕ}

def lookup (H : History l) (h : Fin n → H.J) : Inputs n := fun i => centre (H.U (h i))

def iidTest (H : History l) (f : Inputs n → ℝ) :=
  avg (tensor (fun _ : Fin n => H.ν)) (fun h => f (lookup H h))

theorem iid_eq (H : History l) {f : Inputs n → ℝ} (cf : Continuous f) :
    iidTest H f = ∫ u, f u ∂listLaw (centreLaw H) n := by
  refine Eq.trans ?_ (raw_project _ _ (centre_mix H) f cf)
  unfold raw iidTest
  apply congrArg (avg _)
  funext h
  exact (crush_read (H.U ∘ h) f).symm

def travel (H : History l) (h : Fin n → H.J) (u : Inputs n) :=
  ∑ i, |(u i).val - wild (H.U (h i))|

theorem travel_cont (H : History l) (h : Fin n → H.J) : Continuous (travel H h) := by
  unfold travel
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_subtypeVal.comp (continuous_apply i)).sub continuous_const).abs

theorem travel_avg (H : History l) :
    raw H.ν H.U (fun h : Fin n → H.J => travel H h) = (n:ℝ) * spread H := by
  let F (i : Fin n) (h : Fin n → H.J) (u : Inputs n) := |(u i).val - wild (H.U (h i))|
  have cf (i h) : Continuous (F i h) := by unfold F; fun_prop
  have one (i : Fin n) (h : Fin n → H.J) :
      (∫ u, F i h u ∂ER.joint (H.U ∘ h)) = deviation (H.U (h i)) := by
    let V := fun j => (H.U (h j)).toMeasure
    let f := fun t : UnitInterval => |t.val - wild (H.U (h i))|
    have cont : Continuous f := by unfold f; fun_prop
    have eq := integral_map (μ:=Measure.pi V) (measurePreserving_eval V i).measurable.aemeasurable
      cont.aestronglyMeasurable
    rw [(measurePreserving_eval V i).map_eq] at eq
    exact eq.symm
  have val (i : Fin n) : raw H.ν H.U (F i) = spread H := by
    simp only [raw,one]
    exact avg_tensor_at (fun _ : Fin n => H.ν) (fun j => deviation (H.U j)) i
  refine (raw_sum H.ν H.U univ F cf).trans ?_
  simp only [val,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem travel_dist (H : History l) (h : Fin n → H.J) (u : Inputs n) :
    dist u (lookup H h) ≤ travel H h u := by
  have nn : 0 ≤ travel H h u := sum_nonneg fun _ _ => abs_nonneg _
  rw [dist_pi_le_iff nn]
  intro i
  rw [Subtype.dist_eq,Real.dist_eq]
  exact single_le_sum (f:=fun a => |(u a).val - wild (H.U (h a))|)
    (fun _ _ => abs_nonneg _) (mem_univ i)

variable {k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k)
    (size : 100000000000001 ≤ k) (hl : 129 ≤ log k)
    (hw : d ∈ Set.Icc (ER.left k) (ER.right k))
    (D : ℕ → ℕ) (grows : Tendsto D atTop atTop)

include size hl hw grows in
theorem iid_limit {P : ER.Law} (h : Tendsto (scalar hd hk) atTop (𝓝 P))
    {f : Inputs n → ℝ} (cf : Continuous f) :
    Tendsto (fun l => iidTest (chosen hd hk D l) f) atTop
      (𝓝 (∫ u, f u ∂listLaw P n)) := by
  simp_rw [iid_eq _ cf]
  have cont : Continuous (fun Q : ER.Law => ProbabilityMeasure.pi
      (α := fun _ : Fin n => UnitInterval) (fun _ => Q)) :=
    ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id)
  have read : Continuous (fun Q : ER.Law => ∫ u, f u ∂listLaw Q n) :=
    (ProbabilityMeasure.continuous_integral
      (BoundedContinuousFunction.mkOfCompact (ContinuousMap.mk _ cf))).comp cont
  exact (read.tendsto P).comp (centres_limit hd hk size hl hw D grows h)

#print axioms iid_limit
#print axioms travel_avg
end Response.ERLower.WordKernel

module

public import SATReverseOwnerCost
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section

/-! Block density and normalization. This is the reference input space;
single-site report densities are linear, so no pointwise control near the
boundary of a simplex is used. -/
noncomputable section
open scoped Classical
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport
variable {X A K : Type} [Fintype X] [Fintype A] [Fintype K]
    (p : Probe.Law A) (μ : Probe.Law X) (w : K → X → A)

def localZ (q : K → SimplexRow A) : ℝ :=
  avg μ (fun z => ∏ k, (q k).val (w k z) / p.w (w k z))

theorem localZ_continuous : Continuous (localZ p μ w) := by
  apply continuous_avg μ (fun z (q : K → SimplexRow A) => ∏ k, (q k).val (w k z) / p.w (w k z))
  intro z
  exact continuous_finsetProd _ fun k _ =>
    ((SimplexRow.continuous_at _).comp (continuous_apply k)).div_const _

theorem localZ_one (v : ReportLaw A) (h : ReportLaw.Bary p v)
    (hp : ∀ i, 0 < p.w i) (s : K → Bool) :
    (∫ q, localZ p μ w q ∂Measure.pi (fun k => (v (s k) : Measure (SimplexRow A)))) = 1 := by
  let L := Measure.pi (fun k => (v (s k) : Measure (SimplexRow A)))
  let g (z : X) (k : K) (q : SimplexRow A) := q.val (w k z) / p.w (w k z)
  have hi (z : X) :
      Integrable (fun q : K → SimplexRow A => μ.w z * ∏ k, g z k (q k)) L := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine continuous_const.mul (continuous_finsetProd _ fun k _ => ?_)
    exact ((SimplexRow.continuous_at _).comp (continuous_apply k)).div_const _
  have hv (z : X) (k : K) : (∫ q,g z k q ∂(v (s k) : Measure (SimplexRow A))) = 1 := by
    unfold g
    rw [integral_div,h,div_self (hp _).ne']
  change (∫ q : K → SimplexRow A, ∑ z, μ.w z * ∏ k,g z k (q k) ∂L) = 1
  rw [integral_finsetSum _ (fun z _ => hi z)]
  refine Eq.trans (sum_congr rfl ?_) μ.total
  intro z _
  unfold L
  rw [integral_const_mul,integral_fintype_prod_eq_prod (g z)]
  simp only [hv, prod_const_one, mul_one]

theorem single_tag {D : Type} [Fintype D] [Subsingleton D]
    (tag : X → D) (a : Seen μ tag) (f : X → ℝ) :
    avg (inCell μ tag a) (fun z => f z.val) = avg μ f := by
  conv_rhs => rw [← cell_avg μ tag f]
  have hh (b : Seen μ tag) :
      avg (inCell μ tag b) (fun z => f z.val) = avg (inCell μ tag a) (fun z => f z.val) := by
    rw [Subsingleton.elim b a]
  simp only [hh,avg_const]

#print axioms localZ_one
#print axioms single_tag
end Response.SATModel.ReverseReport

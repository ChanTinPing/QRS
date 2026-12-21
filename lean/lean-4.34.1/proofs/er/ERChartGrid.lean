module

public import ERChartTilt
public import Response.ERLower.ConditionalMix
@[expose] public section

/-! Finite calibrated experiments. In particular a posterior record
may keep the selector, so merging distinct bare priors is unnecessary. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour Response.ER.Probe
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

def Low (μ : ProbabilityMeasure (T k)) :=
  ∀ a, (k:ℝ) * (∫ t, (t.2.val a)^2 ∂μ.toMeasure) ≤ 0.000001

def High (μ : ProbabilityMeasure (T k)) :=
  ∀ a, 1-0.000001 ≤ (k:ℝ) * (∫ t, (t.2.val a)^2 ∂μ.toMeasure)

structure Grid (k : ℕ) where
  D : Type
  X : Type
  fd : Fintype D
  fx : Fintype X
  u : @Probe.Law D fd
  v : D → @Probe.Law X fx
  base : D → UnitInterval
  hard : X → Hard k
  cal : ∀ d a, @avg X fx (v d) (fun x => (hard x).val a) = (1-(base d).val)/(k:ℝ)

attribute [instance] Grid.fd Grid.fx

namespace Grid

variable (G : Grid k)

def point (z : G.D × G.X) : T k := (G.base z.1,G.hard z.2)
def joint := disintegration G.u G.v

def atomic (z : G.D × G.X) : ProbabilityMeasure (T k) :=
  ⟨Measure.dirac (G.point z),by infer_instance⟩

def law := selectorLaw G.joint G.atomic

theorem read (f : C(T k,ℝ)) :
    (∫ t, f t ∂G.law.toMeasure) = avg G.joint (fun z => f (G.point z)) := by
  rw [law,selector_measure,integral_finsetSum_measure]
  · refine sum_congr rfl fun z _ => ?_
    rw [integral_smul_measure,ENNReal.toReal_ofReal (G.joint.nonneg _),smul_eq_mul]
    simp [atomic]
  intro z _
  exact (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_measure
    ENNReal.ofReal_ne_top

theorem iid_read (n : ℕ) (f : C(Fin n → T k,ℝ)) :
    (∫ y, f y ∂iid G.law n) = avg (Probe.iid G.joint (Fin n)) (fun z => f (G.point ∘ z)) := by
  refine (product_selectors_integral (fun _ => G.joint) (fun _ => G.atomic) f).trans ?_
  refine sum_congr rfl fun z _ => congrArg (selectorWeight (fun _ => G.joint) z * ·) ?_
  let m := selectedPhysical (fun _ => G.atomic) z
  have ae : ∀ᵐ y ∂m.toMeasure, ∀ i, y i = G.point (z i) := by
    rw [ae_all_iff]
    intro i
    have h : ∀ᵐ t ∂(G.atomic (z i)).toMeasure, t = G.point (z i) := by simp [atomic]
    exact (Measure.tendsto_eval_ae_ae (μ:=fun j => (G.atomic (z j)).toMeasure) (i:=i)).eventually h
  have eq := integral_congr_ae (f:=f) (g:=fun _ => f (G.point ∘ z))
    (ae.mono fun _ h => congrArg f (funext h))
  simpa [m] using eq

theorem avg_pair (f : G.D × G.X → ℝ) :
    avg G.joint f = avg G.u (fun d => avg (G.v d) (fun x => f (d,x))) := by
  simp only [avg,joint,disintegration,Fintype.sum_prod_type,mul_sum,mul_assoc]

end Grid
#print axioms Grid.iid_read
end Response.ERLower.Chart

module

public import ERScalarBalanced
public import ERChartRead
public import ERChartTensor
@[expose] public section

/-! Integration of a tensor of one-slot tests through independent
history, scalar and report draws. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology ENNReal
open QRSColour

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable {n : ℕ}

variable (t : Half H.J k → Letters hd hk H)
    {Γ : Channel (Letters hd hk H)} (K : Reader Γ)
    (hs : Stationary hk H.ν H.U hd H.build)

variable (strict : K.strict)

local instance : IsProbabilityMeasure Γ.val := Γ.property

abbrev StarSamples (n : ℕ) := Inputs n × (Fin n → Posterior (Letters hd hk H))

def starMeasure (i : Fin n → H.J) : Measure (StarSamples hd hk H n) :=
  (ER.joint (H.U ∘ i)).prod (Draw Γ n)

instance starMeasure_prob (i : Fin n → H.J) :
    IsProbabilityMeasure (starMeasure hd hk H (Γ:=Γ) i) := by
  unfold starMeasure
  infer_instance

theorem at_sample (i : Fin n) :
    Continuous (fun z : StarSamples hd hk H n => (z.1 i,z.2 i)) := by fun_prop

def starSlotMap (i : H.J) : C(Sample hd hk H,ℝ) :=
  ⟨fun z => slot hd hk H t K i z.1 z.2,slot_cont hd hk H t K i⟩

def factorAt (i : Fin n → H.J) (b : Fin n) : C(StarSamples hd hk H n,ℝ) :=
  (starSlotMap hd hk H t K (i b)).comp ⟨fun z => (z.1 b,z.2 b),at_sample hd hk H b⟩

def starDensity (i : Fin n → H.J) : C(StarSamples hd hk H n,ℝ) :=
  ∏ b, factorAt hd hk H t K i b

def viewWord (i : Fin n → H.J) : C(StarSamples hd hk H n,Fin n → Chart.T k) :=
  ⟨fun z b => view hd hk H t K strict (i b) (z.1 b) (z.2 b),
    continuous_pi fun b => (view_cont hd hk H t K strict (i b)).comp
      (at_sample hd hk H b)⟩

def atSlot (k n : ℕ) (i : Fin n) : C(Fin n → Chart.T k,Chart.T k) :=
  ⟨fun y => y i,continuous_apply i⟩

theorem star_split (i : Fin n → H.J) (f : C(Fin n → Chart.T k,ℝ)) :
    (∫ z, starDensity hd hk H t K i z * f (viewWord hd hk H t K strict i z)
      ∂starMeasure hd hk H (Γ:=Γ) i) =
    ∫ u, ∫ q, starDensity hd hk H t K i (u,q) * f (viewWord hd hk H t K strict i (u,q))
      ∂Draw Γ n ∂ER.joint (H.U ∘ i) := by
  have c : Continuous (fun z =>
      starDensity hd hk H t K i z * f (viewWord hd hk H t K strict i z)) :=
    (starDensity hd hk H t K i).continuous.mul
      (f.continuous.comp (viewWord hd hk H t K strict i).continuous)
  exact integral_prod _ (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

set_option maxHeartbeats 650000 in
theorem pure_star (r : ℝ) (f : Fin n → C(Chart.T k,ℝ)) :
    (∫ y, Chart.productTest (atSlot k n) r f y ∂Chart.iid (inputLaw hd hk H t K strict) n) =
    Chart.observeTest (bare H n) (starMeasure hd hk H (Γ:=Γ)) (starDensity hd hk H t K)
      (viewWord hd hk H t K strict) (Chart.productTest (atSlot k n) r f) := by
  let R := readTest hd hk H t K strict
  have split (i : Fin n → H.J) (u : Inputs n) (q : Fin n → Posterior (Letters hd hk H)) :
      starDensity hd hk H t K i (u,q) *
      Chart.productTest (atSlot k n) r f (viewWord hd hk H t K strict i (u,q)) =
        r * ∏ b, R (i b) (f b) (u b) (q b) := by
    simp only [R,readTest,starDensity,_root_.prod_apply,factorAt,starSlotMap,ContinuousMap.comp_apply,Chart.productTest,viewWord,atSlot,ContinuousMap.coe_mk,
      prod_mul_distrib]
    ring
  unfold Chart.observeTest
  simp_rw [star_split,split,integral_const_mul]
  have eq (i : Fin n → H.J) (u : Inputs n) :
      (∫ q, ∏ b, R (i b) (f b) (u b) (q b) ∂Draw Γ n) =
      ∏ b, ∫ q, R (i b) (f b) (u b) q ∂Γ.val :=
    integral_fintype_prod_eq_prod (fun b q => R (i b) (f b) (u b) q)
  simp_rw [eq]
  simp only [Chart.productTest,atSlot,ContinuousMap.coe_mk,integral_const_mul,Probe.scale]
  unfold Chart.iid ER.joint
  rw [integral_fintype_prod_eq_prod (fun b => f b)]
  simp_rw [input_read]
  congr 1
  unfold avg
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro i _
  rw [prod_mul_distrib]
  congr 1
  exact (integral_fintype_prod_eq_prod
    (fun b s => ∫ q, R (i b) (f b) s q ∂Γ.val)
    (μ:=fun b => (H.U (i b)).toMeasure)).symm

#print axioms pure_star
end Response.ERLower.WordKernel

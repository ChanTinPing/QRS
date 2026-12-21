module

public import Response.SAT.GJump
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open Green (priors planes Coeff)
open Reflection
variable {ρ : Law} {A : ChannelLaw} {w : Domain → ℝ} {c : ℝ}

set_option maxHeartbeats 1200000 in
theorem measurable_kernel (c : ℝ) (w : Domain → ℝ) (i j : Domain) :
    Measurable (Function.uncurry (kernel c w i j)) := by
  let f (o : Bool) (x : Draw × UnitInterval) :=
    kernel c w i j ((o,x.1.1.2),x.1.2) x.2
  have he : Function.uncurry (kernel c w i j) =
      fun x => if x.1.1.1 = true then f true x else f false x := by
    funext ⟨⟨⟨o,s⟩,Z⟩,Y⟩
    cases o <;> rfl
  rw [he]
  refine Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) ?_ ?_ <;>
    simp only [f,kernel,raw,pre,post,Green.priors,Green.planes,Green.model,
      Green.Coeff.eval,Green.bend,Green.plane,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop

theorem pool_collapse (h : SafeArm A) (g : Gauge w) (ρ : Law) (c : ℝ) (i j : Domain) :
    (fun z => ∫ Y, kernel c w i j z Y ∂ρ.toMeasure) =ᵐ[pool A ρ]
      fun z => rate c w j z*K ρ w i (jump j z) :=
  (Measure.quasiMeasurePreserving_fst.ae (live_ae h)).mono fun _ hz => collapse ρ g c i j hz

def L (ρ : Law) (A : ChannelLaw) (c : ℝ) (w : Domain → ℝ) (i j : Domain) :=
  ∫ z, (∫ Y, kernel c w i j z Y ∂ρ.toMeasure) ∂pool A ρ

structure Budget (ρ : Law) (A : ChannelLaw) (c : ℝ) (w : Domain → ℝ) : Prop where
  total : ∀ j, Integrable (rate c w j) (pool A ρ)
  bound : ∀ j, (∫ z, rate c w j z ∂pool A ρ) ≤ 1

theorem transport (h : SafeArm A) (hc : 0 ≤ c) (g : Gauge w) (hb : Budget ρ A c w) :
    Barrier.Transport (pool A ρ) (K ρ w) (L ρ A c w) (rate c w) jump where
  nn i := Filter.Eventually.of_forall (rate_nn hc g i)
  total := hb.total
  bound := hb.bound
  meas j i := ((measurable_kernel c w i j).stronglyMeasurable.integral_prod_right'
    (ν := ρ.toMeasure)).aestronglyMeasurable.congr (pool_collapse h g ρ c i j)
  law j i := integral_congr_ae (pool_collapse h g ρ c i j)
end Response.SAT.Frame
#print axioms Response.SAT.Frame.transport
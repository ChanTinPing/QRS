module

public import Response.SAT.GScaleMix
public import Response.SAT.Sample
@[expose] public section
open MeasureTheory Finset
noncomputable section
namespace Response.SAT.Frame
open ER (Law)
variable {ρ : Law} {A : ChannelLaw} {w : Domain → ℝ} {c : ℝ}
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem sampled (hr : Regular ρ) (h : SafeArm A) (hc : 0 ≤ c) (g : Gauge w)
    (hb : Budget ρ A c w) (a : X → ℝ) (f : X → Domain)
    (ha : ∀ i, 0 ≤ a i) (U V : X → X → ℝ)
    (hm : Measurable (fun z : X × X => U z.1 z.2 - V z.1 z.2))
    (hu : Integrable (fun z : X × X => U z.1 z.2) (μ.prod μ))
    (hv : Integrable (fun z : X × X => V z.1 z.2) (μ.prod μ))
    (he : ∀ x y, U x y - V x y =
      a x*a y*(K ρ w (f x) (f y) - L ρ A c w (f x) (f y))) :
    (∫ z, V z.1 z.2 ∂μ.prod μ) ≤ ∫ z, U z.1 z.2 ∂μ.prod μ := by
  rw [← sub_nonneg,← integral_sub hu hv]
  refine Reflection.sample_nonneg (μ := μ) (P := fun _ => True) (K := fun x y => U x y-V x y)
    (by simp) ?_ hm (hu.sub hv) ?_
  · intro x y
    rw [he,he,core_sym ρ w (f x),symmetry hr h hc g hb (f x),mul_comm (a x)]
  intro n x _ b hb'
  have ht := Barrier.finite_scale (moving hr h hc g hb) (fun i => f (x i))
    (fun i => b i*a (x i)) (fun i => mul_nonneg (hb' i) (ha _))
  apply ht.trans_eq
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [he]
  ring

end Response.SAT.Frame
#print axioms Response.SAT.Frame.sampled
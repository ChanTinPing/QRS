module

public import Response.SAT.Endpoint
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.End
open ER (UnitInterval Law)
variable {ρ : Law} {μ ν : ChannelLaw} {d : ℝ} {P : Input → Prop}

structure Stable (P : Input → Prop) : Prop where
  meas : MeasurableSet {x | P x}
  base : P (fullValue,fullValue)
  prod : ∀ x y, P x → P y → P (pairWith mult (x,y))
  warn : ∀ x y, P x → P y → P (pairWith avoid (x,y))
  out : ∀ x y, P x → P y → P (send (x,y))

theorem Stable.push {f : UnitInterval → UnitInterval → UnitInterval}
    (h : Stable P) (hf : Continuous (Function.uncurry f))
    (hP : ∀ x y, P x → P y → P (pairWith f (x,y)))
    (hm : ∀ᵐ x ∂μ.toMeasure, P x) (hn : ∀ᵐ x ∂ν.toMeasure, P x) :
    ∀ᵐ x ∂(pushPair hf μ ν).toMeasure, P x :=
  (ae_map_iff (pair_cont hf).measurable.aemeasurable h.meas).mpr
    (((Measure.quasiMeasurePreserving_fst.ae hm).and
      (Measure.quasiMeasurePreserving_snd.ae hn)).mono fun _ hx => hP _ _ hx.1 hx.2)

theorem Stable.arm (h : Stable P) (hm : ∀ᵐ x ∂μ.toMeasure, P x) (d : ℝ) :
    ∀ᵐ x ∂(armPair d μ).toMeasure, P x := by
  have he (j : ℕ) : ∀ᵐ x ∂(branch μ j).toMeasure, P x := by
    induction j with
    | zero =>
      rw [show (branch μ 0).toMeasure = Measure.dirac (fullValue,fullValue) from rfl]
      simpa using h.base
    | succ j ih => exact h.push mult_cont h.prod ih (h.push avoid_cont h.warn hm hm)
  change ∀ᵐ x ∂Measure.sum (fun j =>
    ENNReal.ofReal (ER.poissonMass (max d 0) j) • (branch μ j).toMeasure), P x
  exact Measure.ae_sum_iff.mpr fun j => Measure.ae_smul_measure (he j) _

theorem Stable.update (h : Stable P) (hm : ∀ᵐ x ∂μ.toMeasure, P x) (d : ℝ) :
    ∀ᵐ x ∂(transform d μ).toMeasure, P x := by
  by_cases hh' : IsProbabilityMeasure (tilted d μ)
  · rw [show transform d μ = (⟨tilted d μ,hh'⟩ : ChannelLaw) from dite_eq_left hh']
    have hh := h.arm hm d
    have hu : ∀ᵐ p ∂stars d μ, P (send p) :=
      ((Measure.quasiMeasurePreserving_fst.ae hh).and
        (Measure.quasiMeasurePreserving_snd.ae hh)).mono fun p hp => h.out _ _ hp.1 hp.2
    exact (ae_map_iff send_meas.aemeasurable h.meas).mpr ((withDensity_absolutelyContinuous _ _).ae_le hu)
  rwa [show transform d μ = μ from dite_eq_right hh']

theorem binary : Stable (fun x => bit x.2.val) where
  meas := by
    unfold bit
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).union
      (measurableSet_eq_fun (by fun_prop) measurable_const)
  base := .inr rfl
  prod := by
    intro x y hx hy
    change bit (x.2.val*y.2.val)
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> norm_num [bit,hx,hy]
  warn := by
    intro x y hx hy
    change bit (1-x.2.val*y.2.val)
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> norm_num [bit,hx,hy]
  out := by
    intro x y hx hy
    change bit (SAT.update x.2.val y.2.val)
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> norm_num [SAT.update,bit,W,force,hx,hy]

theorem diagonal : Stable (fun x => x.2.val = x.1.val) where
  meas := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  base := rfl
  prod := by
    intro x y hx hy
    exact congrArg₂ (· * ·) hx hy
  warn := by
    intro x y hx hy
    exact congrArg (fun z => 1-z) (congrArg₂ (· * ·) hx hy)
  out := by
    intro x y hx hy
    exact congrArg₂ SAT.update hx hy
end Response.SAT.End

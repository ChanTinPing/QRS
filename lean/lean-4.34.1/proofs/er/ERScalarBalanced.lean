module

public import ERScalarLaw
@[expose] public section

/-! Calibration of the compact posterior conditional on the scalar
prior. Both statements use the actual scalar mixture of the tree. -/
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

theorem input_balanced {P : ER.Law} (mix : Mixture H.ν H.U P) :
    Chart.Balanced P (inputLaw hd hk H t K strict) := by
  constructor
  · intro g
    let f : C(Chart.T k,ℝ) := ⟨fun x => g x.1,g.continuous.comp continuous_fst⟩
    have eq (i s) : (∫ q, readTest hd hk H t K strict i f s q ∂Γ.val) = g s := by
      change (∫ q, slot hd hk H t K i s q * g s ∂Γ.val) = g s
      rw [integral_mul_const,slot_mass,one_mul]
    exact (input_read hd hk H t K strict f).trans (by
      refine Eq.trans ?_ (mix g g.continuous)
      exact congrArg (avg H.ν) (funext fun i => integral_congr_ae (Eventually.of_forall (eq i))))
  intro g a
  let f : C(Chart.T k,ℝ) := ⟨fun x => g x.1 * x.2.val a,
    (g.continuous.comp continuous_fst).mul ((Chart.col k).P a).continuous⟩
  have eq (i s) : (∫ q, readTest hd hk H t K strict i f s q ∂Γ.val) =
      g s * ((1-s.val)/(k:ℝ)) := by
    have pt (q) : readTest hd hk H t K strict i f s q =
        g s * ((1-s.val)/(k:ℝ)) * K.read (t (i,some a)) q := by
      change slot hd hk H t K i s q * (g s * (((1-s.val)/(k:ℝ)) *
        K.read (t (i,some a)) q / slot hd hk H t K i s q)) = _
      have hp := slot_pos hd hk H t K strict i s q
      field_simp
    simp_rw [pt]
    rw [integral_const_mul,K.scale,mul_one]
  refine (input_read hd hk H t K strict f).trans ?_
  refine Eq.trans ?_ (mix (fun s => g s * ((1-s.val)/(k:ℝ))) (g.continuous.mul (by fun_prop)))
  exact congrArg (avg H.ν) (funext fun i => integral_congr_ae (Eventually.of_forall (eq i)))

#print axioms input_balanced
end Response.ERLower.WordKernel

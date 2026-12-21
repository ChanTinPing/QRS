module

public import ERScalarPosterior
@[expose] public section

/-! Compatible letter mass is one minus the hard-colour overlap. -/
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

theorem compatibility_pair (p r : Probe.Law (Option (Fin k))) :
    (∑ x : PairLetters k, p.w x.1 * r.w x.2 * compatible x.1 x.2) =
      1 - ∑ a, p.w (some a) * r.w (some a) := by
  have one (x : Option (Fin k)) :
      (∑ y, p.w x * r.w y * compatible x y) =
      p.w x - (if x = none then 0 else p.w x * r.w x) := by
    have eq (y : Option (Fin k)) :
        p.w x*r.w y*compatible x y = p.w x*r.w y -
          if x = none then 0 else if y = x then p.w x*r.w y else 0 := by
      cases x with
      | none => simp [compatible]
      | some a => by_cases h : y = some a <;> simp [compatible,h]
    simp_rw [eq]
    rw [sum_sub_distrib,← mul_sum,r.total,mul_one]
    cases x <;> simp
  rw [Fintype.sum_prod_type]
  simp_rw [one]
  rw [sum_sub_distrib,p.total,Fintype.sum_option]
  simp

theorem kernel_eq (x y : Chart.T k) :
    compactColourKernel hk (Chart.col k) (Chart.u k) (x,y) =
      SATGraph.cash ((∑ w : PairLetters k,
        (letterLaw ((Chart.col k).letter x)).w w.1 *
        (letterLaw ((Chart.col k).letter y)).w w.2 * compatible w.1 w.2) /
        ER.q k x.1 y.1) := by
  rw [compatibility_pair]
  apply congrArg SATGraph.cash
  have den : 1 - geometricArg k (scaledPrior (1/k) (Chart.u k)) (x,y) = ER.q k x.1 y.1 := by
    change 1 - (k:ℝ) * (1/k * (1-x.1.val) * (1/k * (1-y.1.val))) = _
    have nk : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    unfold ER.q
    field_simp
  rw [den]
  simp only [compactDot,_root_.sum_apply]
  rfl

#print axioms kernel_eq
end Response.ERLower.WordKernel

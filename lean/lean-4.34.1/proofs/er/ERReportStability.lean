module

public import ERReportLimit
public import ERReportPrice
public import ERReportTest
@[expose] public section

/-! If paired empirical reports agree in mean on their countable
determining tests, any continuous multiplier can be carried across that
same pairing. Its law may be the actual emitted (not uniform) offers. -/
open scoped Classical BoundedContinuousFunction Topology
open Filter MeasureTheory Finset
open Response.ER Response.ER.Probe Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
local instance : Countable (A →₀ ℕ) :=
  (show Function.Injective (fun j : A →₀ ℕ => (j : A → ℕ)) from
    fun _ _ h => Finsupp.ext (congrFun h)).countable

def momentRead (j : A →₀ ℕ) (Γ : Channel A) : ℝ :=
  ∫ x, clippedMonomial j x.val ∂Γ.val

theorem momentRead_continuous (j : A →₀ ℕ) : Continuous (momentRead j) :=
  ProbabilityMeasure.continuous_integral ((clippedMonomial j).compContinuous subtypeRead)

theorem momentRead_ext {Γ Γ' : Channel A} (h : ∀ j, momentRead j Γ = momentRead j Γ') : Γ = Γ' := by
  apply QRSColour.compact_report_ext _ _ (coordinates (A := A))
  · intro x y ne
    contrapose! ne
    exact Subtype.ext (funext ne)
  · intro j
    have e := h j
    unfold momentRead at e
    simp_rw [clippedMonomial_on_simplex] at e
    exact e

def differenceBCF (g : C(Channel A, ℝ)) : ((Channel A) × (Channel A)) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => |g x.1 - g x.2|,
    ((g.continuous.comp continuous_fst).sub (g.continuous.comp continuous_snd)).abs⟩

theorem continuous_multiplier_drift
    (u : ℕ → ProbabilityMeasure (Channel A × Channel A))
    (h : ∀ j, Tendsto (fun n => ∫ x, |momentRead j x.1 - momentRead j x.2| ∂(u n).val)
      atTop (𝓝 0))
    (g : C(Channel A, ℝ)) :
    Tendsto (fun n => ∫ x, |g x.1 - g x.2| ∂(u n).val) atTop (𝓝 0) := by
  let Φ (ν : ProbabilityMeasure (Channel A × Channel A)) := ∫ x, |g x.1 - g x.2| ∂ν.val
  change Tendsto (Φ ∘ u) atTop (𝓝 0)
  have hn : ∀ n, 0 ≤ Φ (u n) := fun _ => integral_nonneg fun _ => abs_nonneg _
  apply Metric.tendsto_atTop.mpr
  intro ε hp
  by_contra hc
  let B := {n : ℕ | ε ≤ Φ (u n)}
  let D := (atTop : Filter ℕ) ⊓ 𝓟 B
  have hfreq : ∃ᶠ n in atTop, n ∈ B := by
    rw [Filter.Frequently, eventually_atTop]
    simpa [B, not_le, Real.dist_eq, abs_of_nonneg (hn _)] using hc
  have hD : NeBot D := frequently_iff_neBot.mp hfreq
  obtain ⟨ν, hν⟩ := exists_clusterPt_of_compactSpace (map u D)
  let K := D ⊓ comap u (𝓝 ν)
  have hK : NeBot K := by
    rw [← map_neBot_iff u, show map u K = map u D ⊓ 𝓝 ν from Filter.push_pull u D (𝓝 ν), inf_comm]
    exact hν
  have hkD : K ≤ D := inf_le_left
  have hk : K ≤ (atTop : Filter ℕ) := hkD.trans inf_le_left
  have hl : Tendsto u K (𝓝 ν) := tendsto_iff_comap.mpr inf_le_right
  have he (j : A →₀ ℕ) : ∀ᵐ x ∂ν.val, (momentRead j x.1 - momentRead j x.2) = 0 := by
    let f := differenceBCF (⟨momentRead j, momentRead_continuous j⟩ : C(Channel A, ℝ))
    have hzero : (∫ x, f x ∂ν.val) = 0 :=
      tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl f)
        ((h j).mono_left hk)
    have : IsProbabilityMeasure ν.val := ν.property
    have he := (integral_eq_zero_iff_of_nonneg (f := fun x => f x)
      (fun x => abs_nonneg _) (f.integrable _)).mp hzero
    filter_upwards [he] with x hx
    exact abs_eq_zero.mp hx
  have hpairs : ∀ᵐ x ∂ν.val, x.1 = x.2 := by
    filter_upwards [ae_all_iff.mpr he] with x hx
    exact momentRead_ext (fun j => sub_eq_zero.mp (hx j))
  have hΦ : Φ ν = 0 := by
    unfold Φ
    have e : (fun x : Channel A × Channel A => |g x.1 - g x.2|) =ᵐ[ν.val] (fun _ => 0) := by
      filter_upwards [hpairs] with x hx
      simp [hx]
    rw [integral_congr_ae e, integral_zero]
  have hlim : Tendsto (Φ ∘ u) K (𝓝 (Φ ν)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl (differenceBCF g)
  have hbad : ∀ᶠ n in K, ε ≤ Φ (u n) :=
    (eventually_mem_principal B).filter_mono (hkD.trans inf_le_right)
  linarith only [ge_of_tendsto hlim hbad,hΦ,hp]

variable {I : Type} [Fintype I]

/-- Less than a fixed monomial degree times the mean coordinate drift,
under any one common physical-address measure. -/
theorem momentRead_centered_drift {μ : Probe.Law I} {p : Probe.Law A}
    (C C' : Centered μ p) (j : A →₀ ℕ) :
    |momentRead j (centeredChannel C) - momentRead j (centeredChannel C')| ≤
      testSize j * avg μ (fun i => ∑ a, |(C.row i).w a - (C'.row i).w a|) := by
  simp only [momentRead, centeredChannel, atoms_read]
  refine (abs_avg_sub _ _ _).trans ?_
  rw [← Probe.scale]
  apply Probe.mono
  intro i
  exact clippedMonomial_variation j (C.row i).w (C'.row i).w

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.continuous_multiplier_drift
#print axioms Response.ERLower.ReportFixed.momentRead_centered_drift

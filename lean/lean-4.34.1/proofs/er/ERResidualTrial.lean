module

public import ERResidualStage
@[expose] public section

/-! The vanishing test on late trials can be checked entirely
on unmodified empirical posterior laws of physical addresses. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
variable {d : ℝ} {k l : ℕ}
    {hd : 0 < d} {π : Stars l A k} {rev : A → A}

namespace Trial
variable (z : Trial hd π rev)

def read (f : Channel A → ℝ) :=
  letI := z.row.letters
  letI := z.row.coordinates
  letI := reserve_ne l z.size
  letI : NeZero (depths z.size) := ⟨(depth_bounds l z.size).1.ne'⟩
  rawAverage (z.row.shorter (suffix_size z.lower)).trial (tapes π 0)
    starTags (portLayout l) (depths z.size) f

theorem size_lim : Tendsto (Trial.size (hd:=hd) (π:=π) (rev:=rev))
    (late hd π rev) atTop := tendsto_comap

theorem recover {p₀ : ℝ} (h₀ : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ (marginal hd π).w a)
    (f : C(Channel A, ℝ)) (lim : Tendsto (fun z : Trial hd π rev => z.read f)
      (late hd π rev) (𝓝 0)) :
    Tendsto (fun z : Trial hd π rev => ∫ Γ, f Γ ∂(z.law h₀ hp₀).val)
      (late hd π rev) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [size_lim.eventually (uniform_recenter h₀ f (half_pos he)),
    Metric.tendsto_nhds.mp lim _ (half_pos he)] with z step h
  let := z.row.letters
  let := z.row.coordinates
  let := reserve_ne l z.size
  let : NeZero (depths z.size) := ⟨(depth_bounds l z.size).1.ne'⟩
  have e : |(∫ Γ, f Γ ∂(z.law h₀ hp₀).val) - z.read f| ≤ ε/2 :=
    stage_recenter (z.row.shorter (suffix_size z.lower)).trial (tapes π 0)
      starTags (portLayout l) (marginal hd π) h₀ hp₀ z.size (z.row.prefix_near z.lower)
      (depths z.size) f step
  rw [←Real.dist_eq] at e
  exact (dist_triangle _ (z.read f) _).trans_lt ((add_lt_add_of_le_of_lt e h).trans_eq
    (add_halves ε))

end Trial

def FiniteResidual (hd : 0 < d) (π : Stars l A k) (rev : A → A) :=
  ∀ (j : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ), Tendsto
    (fun z : Trial hd π rev => z.read (fun Γ =>
      residual (socketWeight hd) (macroRaw hd π rev) (clippedMonomial j) Γ * g Γ))
    (Trial.late hd π rev) (𝓝 0)

theorem residual_of_finite (p : ∀ a, 0 < supply hd π a) (h : FiniteResidual hd π rev) :
    ResidualAt hd π rev := by
  have ne : (univ : Finset A).Nonempty := by
    by_contra hn
    have e := (marginal hd π).total
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at e
    exact zero_ne_one e
  obtain ⟨a,_,ha⟩ := exists_min_image univ (supply hd π) ne
  refine ⟨_,p a,(fun b => ha b (mem_univ b)),?_⟩
  intro j g
  let t := residual (socketWeight hd) (macroRaw hd π rev) (clippedMonomial j)
  exact Trial.recover (p a) (fun b => ha b (mem_univ b))
    ⟨fun Γ => t Γ * g Γ,t.continuous.mul g.continuous⟩ (h j g)

#print axioms residual_of_finite
end Response.ERLower.Macro

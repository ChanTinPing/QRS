module

public import ERResidualDecay
@[expose] public section

/-! Replace the actually sampled socket by the fixed socket law
without asserting independence of the price and the visible graph. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins

variable {l k : ℕ} {d : ℝ} {hd : 0 < d} {π : Stars l A k} {rev : A → A}
namespace Trial
variable (z : Trial hd π rev) (a : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ)

def rootedRead :=
  letI := z.row.letters
  letI := z.row.coordinates
  letI := reserve_ne l z.size
  letI : NeZero (depths z.size) := ⟨(depth_bounds l z.size).1.ne'⟩
  returnRead (z.row.shorter (suffix_size z.lower)) (depths z.size) a g

theorem rooted_bound {p₀ : ℝ} (hp₀ : ∀ c, p₀ ≤ (marginal hd π).w c)
    (ht : tolerance z.size < p₀) (hδ : lossTail A z.size < 1)
    (rare : ∀ n m : ℕ, n ≤ N d l z.size → m ≤ n*B l → 0 < n → 0 < m →
      exposure A l n m (radius z.size) ≤ lossTail A z.size) :
    |z.rootedRead a g - z.rightRead a g| ≤
      (Fintype.card (FactoryPort l):ℝ) * (socketCap hd π rev a g * z.priceError p₀) := by
  let := z.row.letters
  let := z.row.coordinates
  let := reserve_ne l z.size
  let : NeZero (depths z.size) := ⟨(depth_bounds l z.size).1.ne'⟩
  let b := z.row.shorter (suffix_size z.lower)
  have hb : 0 < hiddenPairs l z.size+B l := by have := B_pos l; omega
  have scale : radius z.size ≤ ((hiddenPairs l z.size+B l:ℕ):ℝ)*tolerance z.size :=
    (tolerance_bound l z.size).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_right _ _)) (tol_pos _))
  exact return_bound b (depths z.size) a g hp₀ ht (tol_pos z.size) hb scale
    (rare _ _ z.upper.le (by have := b.size; omega) b.blocks b.requests) hδ

theorem rooted_limit {p₀ : ℝ} (hp : 0 < p₀) (hp₀ : ∀ c, p₀ ≤ (marginal hd π).w c)
    (u : ℕ → Trial hd π rev) (hz : Tendsto (fun i => (u i).size) atTop atTop) :
    Tendsto (fun i => (u i).rootedRead a g - (u i).rightRead a g) atTop (𝓝 0) := by
  have lim := ((price_decay hp u hz).const_mul (socketCap hd π rev a g)).const_mul
    (Fintype.card (FactoryPort l):ℝ)
  simp only [mul_zero] at lim
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hz.eventually (tolerance_limit.eventually (gt_mem_nhds hp)),
    hz.eventually (loss_small A),hz.eventually (exposure_uniform hd A l),
    lim.eventually (gt_mem_nhds he)] with i ht hδ h small
  rw [Real.dist_eq,sub_zero]
  exact (rooted_bound (u i) a g hp₀ ht hδ h).trans_lt small

#print axioms rooted_limit
end Trial
end Response.ERLower.Macro

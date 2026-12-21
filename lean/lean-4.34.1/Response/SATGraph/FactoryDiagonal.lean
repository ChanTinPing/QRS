module

public import Response.SATGraph.PaperFactory
@[expose] public section

/-!
# A diagonal of fixed factories suffices

The variable alphabet, number of public types, block size, test family,
tail cutoff and repair depth may all change between factories. At each
invocation these are fixed *before* taking the large-graph limit.
-/

open scoped Classical Topology
open Finset Filter Response.ER Response.ER.Probe Response.SATModel
noncomputable section
namespace Response.SATGraph

open Response.Regular

namespace PaperFactory

variable {α Ψ : ℝ}

/-- A finite task. `soft` counts only already filled clauses. The score
is at exact fixed points and uses the common mean per-socket histogram. -/
structure Task (F : PaperFactory α) (Ψ ε : ℝ) (T : Finset Shape) : Prop where
  soft : ∀ᶠ t in atTop, F.repairs t ≤ ε
  profiles : ∀ a ∈ T, 0 < degree a → ∀ᶠ t in atTop, F.short t a ≤ ε
  score : F.sampler.FixedBound ((Ψ+ε)*F.u/α)

def Available (α Ψ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ T : Finset Shape, ∃ F : PaperFactory α, F.Task Ψ ε T

variable (ha : 0 < α) (hb : 0 ≤ Ψ) (h : Available α Ψ)

def step (n : ℕ) : ℝ := 1 / (n+1:ℝ)

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

structure Fits (n : ℕ) (Ψ : ℝ) (T : Finset Shape) (F : PaperFactory α) (t : ℕ) : Prop where
  grows : n ≤ population α F.u t
  ratio : dist (F.ratio t) α ≤ step n
  holes : (↑(t^300:ℕ):ℝ) / population α F.u t ≤ step n
  soft : F.repairs t ≤ step n
  profiles : ∀ a ∈ T, 0 < degree a → F.short t a ≤ step n
  bill : F.bill t ≤ Ψ + 2 * step n

include ha hb h

theorem choose_factory (n : ℕ) (T : Finset Shape) :
    ∃ (F : PaperFactory α) (t : ℕ), Fits n Ψ T F t := by
  have e := step_pos n
  obtain ⟨F,hF⟩ := h (step n) e T
  have hp : ∀ᶠ t in atTop, ∀ a ∈ T, 0 < degree a → F.short t a ≤ step n := by
    apply (eventually_all_finset T).mpr
    intro a hat
    by_cases h' : 0 < degree a
    · exact (hF.profiles a hat h').mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ h'' => False.elim (h' h'')
  have hd := (F.density ha).eventually (Metric.ball_mem_nhds α e)
  have hh := (F.holes_vanish ha).eventually (gt_mem_nhds e)
  have he := F.bill_bound ha (add_nonneg hb e.le) hF.score e
  refine ⟨F,?_⟩
  apply Eventually.exists (f:=atTop)
  filter_upwards [(F.population_grows ha).eventually (eventually_ge_atTop n),hp,
    hd,hh,hF.soft,he] with t ht h1 h2 h3 h4 h5
  exact ⟨ht,(Metric.mem_ball.mp h2).le,h3.le,h4,h1,h5.trans_eq (by ring)⟩


theorem Available.portfolio :
    ∃ (Z : ℕ → Type) (_ : ∀ i, Fintype (Z i)), Nonempty (Portfolio α Ψ Z) := by
  obtain ⟨f,hf⟩ := exists_surjective_nat Shape
  let T := fun n => (range n).image f
  choose F t ok using fun n => choose_factory ha hb h n (T n)
  have he : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun i => (F i).Tag (t i), fun i => inferInstance, ⟨?_⟩⟩
  refine ⟨(fun i => population α (F i).u (t i)), (fun i => (t i)^400*(F i).u),
    (fun i => (t i)^300), (fun _ => Nat.succ_pos _), (fun i => (F i).assign (t i)),
    (fun i => (F i).tags (t i)), (fun i => (F i).graph (t i)), (fun i => Ψ+2*step i),
    tendsto_atTop_mono (fun i => (ok i).grows) tendsto_id, ?_, ?_, ?_, ?_,
    Eventually.of_forall (fun i => (ok i).bill), ?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => dist_nonneg) (fun i => (ok i).ratio)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => by positivity) (fun i => (ok i).holes)
  · intro a da
    obtain ⟨j,rfl⟩ := hf a
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    · exact Eventually.of_forall fun _ => Probe.nonneg _ fun _ => le_max_left _ _
    filter_upwards [eventually_gt_atTop j] with i hi
    exact (ok i).profiles _ (mem_image_of_mem f (mem_range.mpr hi)) da
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => div_nonneg (Probe.nonneg _ (fun _ => Probe.nonneg _ (fun _ =>
        Nat.cast_nonneg _))) (Nat.cast_nonneg _)) (fun i => (ok i).soft)
  · simpa only [mul_zero,add_zero] using (he.const_mul 2).const_add Ψ

theorem Available.bound : minDensity α ≤ √(α*Ψ/2) := by
  obtain ⟨Z,hZ,⟨W⟩⟩ := Available.portfolio ha hb h
  exact W.graph_bound ha

omit hb h in
theorem Available.zero (h0 : Available α 0) :
    Tendsto (fun n => energy n α) atTop (𝓝 0) := by
  obtain ⟨Z,hZ,⟨W⟩⟩ := Available.portfolio ha le_rfl h0
  exact (W.decode ha).zero_energy ha.le

end PaperFactory

end Response.SATGraph

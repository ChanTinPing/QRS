module

public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import Mathlib.Topology.Instances.Real.Lemmas
@[expose] public section

/-! SOURCE-ONLY. Two pure interfaces beneath the real fitted factory:
an injection of literal repeated rows, and the inner-scale normalized ratio.
No private SAT graph, report stack or current factory is imported. -/

noncomputable section
open scoped Classical BigOperators Topology
open Finset Filter
namespace Response.SATModel.CensusReturn

theorem profile_floor_count_le_of_embedding
    {V R K : Type} [Fintype V] [Fintype R]
    (c : V → ℕ) (original : V → K) (actual : R → K) (a : K)
    (f : (Σ w : {z : V // original z = a}, Fin (c w.val)) ↪ R)
    (hf : ∀ x, actual (f x) = a) :
    (∑ w ∈ Finset.univ.filter (fun w => original w = a), c w) ≤
      Fintype.card {r : R // actual r = a} := by
  let i : (Σ w : {z : V // original z = a}, Fin (c w.val)) →
      {r : R // actual r = a} := fun x => ⟨f x,hf x⟩
  have hi : Function.Injective i := fun _ _ h =>
    f.injective (congrArg Subtype.val h)
  rw [← Finset.sum_subtype_eq_sum_filter]
  simpa only [Finset.subtype_univ, Fintype.card_sigma, Fintype.card_fin] using
    Fintype.card_le_of_injective i hi

theorem profile_ratio_eventual_margin
    {f u : ℕ → ℝ} {q b p ε : ℝ} (hb : b ≠ 0) (hε : 0 < ε) (hp : p ≤ q)
    (hf : Tendsto (fun N : ℕ => f N / N) atTop (𝓝 q))
    (hu : Tendsto (fun N : ℕ => u N / N) atTop (𝓝 b)) :
    ∀ᶠ N : ℕ in atTop, p - f N / u N * b < ε := by
  have hLim := ((hf.div hu hb).mul_const b).const_sub p
  rw [div_mul_cancel₀ _ hb] at hLim
  have hδ : p - q < ε := (sub_nonpos.mpr hp).trans_lt hε
  filter_upwards [hLim.eventually (gt_mem_nhds hδ), eventually_gt_atTop (0 : ℕ)] with N hN hNpos
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  change p - ((f N / (N : ℝ)) / (u N / (N : ℝ))) * b < ε at hN
  rwa [div_div_div_cancel_right₀ hN'] at hN

#print axioms profile_floor_count_le_of_embedding
#print axioms profile_ratio_eventual_margin

end Response.SATModel.CensusReturn

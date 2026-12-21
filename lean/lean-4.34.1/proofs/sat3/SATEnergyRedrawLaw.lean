module

public import SATEnergyRedrawGarden
public import Response.SATGraph.Occupancy
@[expose] public section

/-! Exact disintegration of the redraw sampler. Giving each owner
a fresh independent permutation is an implementation of sampling
whole words uniformly with replacement within the public type. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.CensusReturn
set_option maxHeartbeats 450000

section
variable {I J : Type} [Fintype I] [Fintype J]

theorem redraw_comm (μ : Probe.Law I) (ν : Probe.Law J) (f : I → J → ℝ) :
    avg μ (fun i => avg ν (f i)) = avg ν (fun j => avg μ (fun i => f i j)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _)

theorem uniform_redraw_symm [Nonempty I] (e : Equiv.Perm I) (f : I → ℝ) :
    avg (Probe.uniform I) (fun x => f (e x)) = avg (Probe.uniform I) f := by
  unfold avg
  exact Equiv.sum_comp e (fun x => (Fintype.card I : ℝ)⁻¹ * f x)

theorem uniform_orbit [Nonempty I] [Nonempty J] (π : I → Equiv.Perm J)
    (x : J) (trans : ∀ y : J, ∃ e : Equiv.Perm I, ∀ i, π (e i) x = π i y)
    (f : J → ℝ) :
    avg (Probe.uniform I) (fun i => f (π i x)) = avg (Probe.uniform J) f := by
  have h (y : J) : avg (Probe.uniform I) (fun i => f (π i y)) =
      avg (Probe.uniform I) (fun i => f (π i x)) := by
    obtain ⟨e,he⟩ := trans y
    simpa only [he] using uniform_redraw_symm e (fun i => f (π i x))
  have h' (i : I) : avg (Probe.uniform J) (fun y => f (π i y)) =
      avg (Probe.uniform J) f := uniform_redraw_symm _ _
  have hm := redraw_comm (Probe.uniform I) (Probe.uniform J) (fun i y => f (π i y))
  simp only [h',h,avg_const] at hm
  exact hm.symm

end

variable {Y V : Type} [Fintype V] {u : ℕ} [NeZero u]
    (degree : V → ℕ) (r : OrderedVariablePorts degree → Bool × Y)

abbrev RowOf (x : V) := {y : V // signType degree r y = signType degree r x}

instance rowOf_nonempty (x : V) : Nonempty (RowOf degree r x) := ⟨⟨x,rfl⟩⟩

def rowPermAt (x : V) (z : Seed degree r u) : Equiv.Perm (RowOf degree r x) :=
  z.2.1.subtypeEquiv (fun y => by rw [z.2.2 y])

theorem left_uniform (x : Fin u) (f : Fin u → ℝ) :
    avg (Probe.uniform (Seed degree r u)) (fun z => f (z.1 x)) =
      avg (Probe.uniform (Fin u)) f := by
  apply uniform_orbit (fun z : Seed degree r u => z.1) x _ f
  intro y
  let e : Equiv.Perm (Seed degree r u) :=
    Equiv.prodCongr (Equiv.mulRight (Equiv.swap x y)) (Equiv.refl _)
  exact ⟨e,fun z => congrArg z.1 (Equiv.swap_apply_left x y)⟩

def swapRow (x : V) (y : RowOf degree r x) : Equiv.Perm (RPerm degree r) :=
  let τ := Equiv.swap x y.val
  have h (i : V) : signType degree r (τ i) = signType degree r i := by
    by_cases hx : i=x
    · rw [hx,show τ x = y.val by simp [τ]]
      exact y.property
    by_cases hy : i=y.val
    · rw [hy,show τ y.val = x by simp [τ]]
      exact y.property.symm
    rw [show τ i = i from Equiv.swap_apply_of_ne_of_ne hx hy]
  (Equiv.mulRight τ).subtypeEquiv fun σ => by
    constructor
    · intro hs i
      change signType degree r (σ (τ i)) = _
      rw [hs,h]
    · intro hs i
      have hh : signType degree r (σ (τ (τ i))) = signType degree r (τ i) := hs (τ i)
      rw [h,show τ (τ i) = i from Equiv.swap_apply_self _ _ _] at hh
      exact hh

omit [NeZero u] in
theorem right_uniform (x : V) (f : RowOf degree r x → ℝ) :
    avg (Probe.uniform (Seed degree r u)) (fun z => f (rowPermAt degree r x z ⟨x,rfl⟩)) =
      avg (Probe.uniform (RowOf degree r x)) f := by
  apply uniform_orbit (rowPermAt degree r x) ⟨x,rfl⟩ _ f
  intro y
  let e : Equiv.Perm (Seed degree r u) :=
    Equiv.prodCongr (Equiv.refl _) (swapRow degree r x y)
  exact ⟨e,fun z => Subtype.ext (congrArg z.2.1 (Equiv.swap_apply_left x y.val))⟩

omit [NeZero u] in
theorem redraw_independent (f : Owners u V → Seed degree r u → ℝ) :
    avg (iid (Probe.uniform (Seed degree r u)) (Owners u V))
      (fun s => ∏ i, f i (s i)) = ∏ i, avg (Probe.uniform (Seed degree r u)) (f i) :=
  avg_prod_iid _ f

#print axioms left_uniform
#print axioms right_uniform
#print axioms redraw_independent
end Response.SATModel.CensusReturn

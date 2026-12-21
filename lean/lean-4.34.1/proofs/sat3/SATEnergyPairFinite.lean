module

public import SATEnergyNativeTaxes
public import SATEnergyRedrawTotal
@[expose] public section

/-! A single supporting line of x log x pays for every discarded
coordinate of the edge. -/
noncomputable section
open scoped Classical ENNReal Topology
open Filter Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport.Pair
variable {A J : Type} [Fintype A] [Countable J]
    (p : Probe.Law A) (v : ReportLaw A) (f : A → Option J)
    (s : Finset J)

def mark (a : A) : Option ↥s :=
  if h : ∃ j : ↥s, f a = some j.val then some h.choose else none

omit [Countable J] [Fintype A] in
theorem mark_eq (a : A) (j : ↥s) : mark f s a = some j ↔ f a = some j.val := by
  unfold mark
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun hh => Subtype.ext (Option.some.inj (h.choose_spec.symm.trans hh))⟩
  next h => exact iff_of_false (by simp) (fun e => h ⟨_,e⟩)

abbrev dup (j : J) (_ : Fin 2) : J := j

def value (π : J → ℝ) (R : Bool → ProbabilityMeasure (CompactPosterior J)) :=
  finiteCost (fun j : ↥s => dup j.val)
    (fun j => π j.val / ∏ k : Fin 2, π (dup j.val k)) (fun k => R (!finTwoEquiv k))

def adjust (π : J → ℝ) (r : ℝ) :=
  (1 - ∑ j ∈ s, π j) * (1 + Real.log r) - r

theorem finite_lower (h : ReportLaw.Bary p v) (hp : ∀ x, 0 < p.w x)
    (hi : ∀ j ∈ s, ∀ a b, f a = some j → f b = some j → a = b)
    {r : ℝ} (hr : 0 < r) :
    value s (fun j => fibreWeight f p.w (some j)) (fun b => cutLaw f (v (!b))) +
      adjust s (fun j => fibreWeight f p.w (some j)) r ≤ edgePrice p v := by
  let π := fun j => fibreWeight f p.w (some j)
  let w := fun (_ : Fin 2) (a : A) => a
  let tags := fun j : ↥s => dup j.val
  let S := chargedSet (mark f s)
  have hs (x : A) (j : ↥s) (e : mark f s x = some j) (k : Fin 2) (b : A) :
      f b = some (tags j k) ↔ b=w k x :=
    ⟨fun hb => hi j.val j.property _ _ hb ((mark_eq f s x j).mp e),
      fun hb => hb ▸ (mark_eq f s x j).mp e⟩
  have ht (x : A) (j : ↥s) (e : mark f s x = some j) (k : Fin 2) :
      p.w (w k x) = π (tags j k) := by
    simp only [π,fibreWeight,sum_filter,hs x j e k]
    simp
  have hc : (∑ i ∈ S, p.w i) = ∑ j ∈ s,π j := by
    have hh := by_mark p (mark f s) 1 (fun j => π j.val) (fun _ => 1) (fun _ => 1)
      (fun _ _ _ => rfl) (by intro j; simp [π,fibreWeight,sum_filter,mark_eq]; apply Finset.sum_congr rfl; intro a _; by_cases hx : f a = some j.val <;> simp [hx])
    simp only [one_mul,mul_one] at hh
    exact hh.trans (Finset.sum_attach s π)
  have hu : (∑ i ∈ Sᶜ, p.w i) = 1 - ∑ j ∈ s,π j := by
    rw [← hc,eq_sub_iff_add_eq,add_comm,sum_add_sum_compl]
    exact p.total
  have he := partial_fee p p w v finTwoEquiv f tags (mark f s) 1
    (fun j => π j.val) π hs ht (by intro j; simp [π,fibreWeight,sum_filter,mark_eq]; apply Finset.sum_congr rfl; intro a _; by_cases hx : f a = some j.val <;> simp [hx]) h hp
  simp only [one_mul,cash,Real.log_one,mul_zero,zero_mul,add_zero] at he
  have hh := full_price_lower p p w v finTwoEquiv h hp S hr
  rw [← sum_mul,hu] at hh
  unfold value adjust
  simp only [Bool.not_not]
  rw [← add_sub_assoc]
  rw [← he] at hh
  exact hh

#print axioms finite_lower
end Response.SATModel.ReverseReport.Pair

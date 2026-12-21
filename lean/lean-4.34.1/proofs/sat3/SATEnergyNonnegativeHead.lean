module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
@[expose] public section
/-! Lower bounds via finite dictionaries. No uniform cardinality estimate
over public types is needed. -/
noncomputable section
open scoped Classical Topology
open Filter Finset
namespace Response.SATModel.ReverseReport
variable {I J X : Type*} {F : Filter X} {u v : X → ℝ} {a b : ℝ}

def Covered (F : Filter X) (u : X → ℝ) (a : ℝ) : Prop :=
  ∀ b : ℝ, b < a → ∀ᶠ x in F, b < u x

theorem Covered.of_limit (h : Tendsto u F (𝓝 a)) : Covered F u a :=
  fun _ hb => h.eventually (lt_mem_nhds hb)

theorem Covered.relax (h : Covered F u a) (he : u ≤ᶠ[F] v) : Covered F v a := by
  intro c hc
  filter_upwards [h c hc,he] with x hx hy using hx.trans_le hy

theorem Covered.net {G : Filter J} [NeBot G] (t : J → ℝ) (ht : Tendsto t G (𝓝 a))
    (h : ∀ j,Covered F u (t j)) : Covered F u a := by
  intro c hc
  obtain ⟨j,hj⟩ := (ht.eventually (lt_mem_nhds hc)).exists
  exact h j c hj

theorem Covered.plus (h : Covered F u a) (k : Covered F v b) :
    Covered F (fun x => u x + v x) (a+b) := by
  intro c hc
  let r := (a+b-c)/2
  filter_upwards [h (a-r) (by unfold r;linarith),k (b-r) (by unfold r;linarith)] with x hx hy
  unfold r at *
  linarith only [hx,hy]

theorem Covered.scale (h : Covered F u a) {r : ℝ} (hr : 0 < r) :
    Covered F (fun x => r * u x) (r*a) := by
  intro c hc
  filter_upwards [h _ ((div_lt_iff₀' hr).mpr hc)] with x hx using (div_lt_iff₀' hr).mp hx

theorem Covered.finite {g : I → X → ℝ} {a : I → ℝ}
    (S : Finset I) (h : ∀ i,Covered F (g i) (a i)) :
    Covered F (fun x => ∑ i ∈ S, g i x) (∑ i ∈ S,a i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact fun _ hc => Eventually.of_forall fun _ => hc
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).plus ih

theorem Covered.series {g : I → X → ℝ} {t : I → ℝ}
    (ht : HasSum t a) (h : ∀ i,Covered F (g i) (t i))
    (hc : ∀ S : Finset I, ∀ᶠ x in F,(∑ i ∈ S,g i x) ≤ u x) :
    Covered F u a :=
  Covered.net (fun S : Finset I => ∑ i ∈ S,t i) ht fun s =>
    (Covered.finite s h).relax (hc s)

theorem Covered.nonnegative [NeBot F] (h : Covered F u a) (hu : ∀ᶠ x in F, u x ≤ b) :
    a ≤ b := by
  by_contra! hn
  obtain ⟨x,hx,hy⟩ := ((h b hn).and hu).exists
  exact hx.not_ge hy

#print axioms Covered.series
end Response.SATModel.ReverseReport

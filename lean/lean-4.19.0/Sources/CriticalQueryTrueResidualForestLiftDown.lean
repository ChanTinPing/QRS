module

public import CriticalQueryTrueResidualForestDownUpProject
public import Mathlib.Data.Finset.Sum
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

def forestFeasibleErase (F : Finset E→Prop) (hDownClosed : ∀ x y : Finset E,y⊆x → F x→F y)
    (x : FeasibleEdgeState E F) (e : E) : FeasibleEdgeState E F :=
  ⟨x.val.erase e,hDownClosed x.val _ (erase_subset _ _) x.property⟩

abbrev forestLiftRoster (F : Finset E→Prop) (m : ℕ) :=
  FeasibleEdgeState E F × Finset (Fin m)

def forestLiftErase (F : Finset E→Prop) (hDownClosed : ∀ x y : Finset E,y⊆x → F x→F y)
    {m : ℕ} (x : forestLiftRoster F m) (i : E⊕Fin m) :
    forestLiftRoster F m :=
  match i with
  | Sum.inl e => (forestFeasibleErase F hDownClosed x.1 e,x.2)
  | Sum.inr j => (x.1,x.2.erase j)

def uniformRosterPoint {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X) (hS : S.Nonempty) : FiniteLaw X where
  mass e := if e∈S then 1/(S.card:ℝ) else 0
  nonneg e := by split <;> positivity
  total := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    have h : (S.card:ℝ)≠0 := by exact_mod_cast hS.card_pos.ne'
    rw [mul_one_div,div_self h]

def forestLiftDown (F : Finset E→Prop) (hDownClosed : ∀ x y : Finset E,y⊆x → F x→F y)
    {m : ℕ} (x : forestLiftRoster F m) (hx : (x.1.val.disjSum x.2).Nonempty) :
    FiniteLaw (forestLiftRoster F m) :=
  mapLaw (uniformRosterPoint (x.1.val.disjSum x.2) hx) (forestLiftErase F hDownClosed x)

theorem forest_lift_down_real_energy (F : Finset E→Prop) (hDownClosed : ∀ x y : Finset E,y⊆x → F x→F y)
    {m : ℕ} (x : forestLiftRoster F m) (hx : (x.1.val.disjSum x.2).Nonempty)
    (hm : x.1.val.card+x.2.card=m) (f : FeasibleEdgeState E F→ℝ) :
    (∑ y,(forestLiftDown F hDownClosed x hx).mass y*(f x.1-f y.1)^2)=
      (∑ e∈x.1.val,(f x.1-f (forestFeasibleErase F hDownClosed x.1 e))^2)/(m:ℝ) := by
  classical
  let g : forestLiftRoster F m→ℝ := fun y=>(f x.1-f y.1)^2
  change pathMean (forestLiftDown F hDownClosed x hx) g=_
  unfold forestLiftDown
  rw [FixedSample.pathMean_mapLaw]
  unfold pathMean
  simp only [uniformRosterPoint,Function.comp_apply,g,ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter,
    card_disjSum,hm]
  simp only [←map_inl_disjUnion_map_inr,sum_disjUnion,sum_map,Function.Embedding.inl,Function.Embedding.inr,forestLiftErase,
    sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero,sum_const_zero,add_zero,←mul_sum]
  ring

end
end JSP960.CriticalQuery.Predictable

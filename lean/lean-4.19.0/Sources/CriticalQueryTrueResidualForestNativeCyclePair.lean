module

public import CriticalQueryTrueResidualForestNativeEarPairBudget
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestCycleSupport (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∃ m,3≤m+1 ∧ ∃ g : Fin (m+1)→V,Function.Injective g ∧
    (∀ i,G.Adj (g i) (g (i+1))) ∧ univ.image g=D

theorem forest_intersecting_raw_cycle_overlap_budget (G : SimpleGraph V)
    {n M : ℕ} [NeZero n] (e : Fin n↪V)
    (hE : ∀ x y,G.Adj (e x) (e y)→y=x+1 ∨ y=x-1)
    (S : Finset (Finset V)) (q : ℝ) (hq : 0≤q)
    (hG : ∀ D∈S,forestCycleSupport G D)
    (hM : ∀ D∈S,D.card≤M)
    (hIn : ∀ D∈S,¬Disjoint D (univ.image e))
    (hDiff : ∀ D∈S,D≠univ.image e)
    (W : ℝ) (hW : 2*(∑ z : ForestBoundedEar V n (M+1),
      forestActualEarWeight (forestAdjMatrix G) e q z)≤W) (hW₁ : W<1) :
    (∑ D∈S,q^(D\(univ.image e)).card)≤W/(1-W) := by
  have hf (D : Finset V) (hD : D∈S) (m : ℕ) (g : Fin (m+1)→V)
      (hg : Function.Injective g) (hU : univ.image g=D) : m+1=D.card := by
    rw [←hU,card_image_of_injective _ hg,card_univ,Fintype.card_fin]
  refine forest_intersecting_cycle_conditional_ear_budget e S q hq ?_ ?_ W hW hW₁
  · intro D hD
    obtain ⟨m,hm,g,hg,hA,hU⟩ := hG D hD
    exact ⟨(hf D hD m g hg hU) ▸ hm,hM D hD⟩
  · intro D hD
    obtain ⟨m,hm,g,hg,hA,hU⟩ := hG D hD
    have hStart : ∃ i j,e j=g i := by
      have H := hIn D hD
      rw [Finset.disjoint_left] at H
      push Not at H
      obtain ⟨x,hx,hy⟩ := H
      rw [←hU] at hx
      obtain ⟨i,hi,he⟩ := mem_image.mp hx
      obtain ⟨j,hj,hf⟩ := mem_image.mp hy
      exact ⟨i,j,hf.trans he.symm⟩
    have hStop : ¬∀ x,(∃ i,g i=x)↔(∃ j,e j=x) := by
      intro H
      apply hDiff D hD
      rw [←hU]
      ext x
      simpa only [mem_image,mem_univ,true_and] using H x
    obtain ⟨k,hk,hChart⟩ := forest_intersecting_distinct_cycles_to_chart G n m hm e hE g hg hA hStart hStop
    have hS : (fun x=>∃ i,g i=x)=(fun x=>x∈D) := by
      rw [←hU]
      funext x
      exact propext (by simp)
    exact ⟨k,hk.trans ((hf D hD m g hg hU) ▸ hM D hD),hS ▸ hChart⟩

#print axioms forest_intersecting_raw_cycle_overlap_budget
end
end JSP960.CriticalQuery.FixedSample

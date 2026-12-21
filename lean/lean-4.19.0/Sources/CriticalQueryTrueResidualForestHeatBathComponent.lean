module

public import CriticalQueryTrueResidualForestHeatBathTouch
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype E] [DecidableEq E]

theorem forest_heatbath_total_rate
    (F : Finset E→Prop) (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (x : FeasibleEdgeState E F) :
    (∑ y : FeasibleEdgeState E F,edgeHeatBathRate p x.val y.val)≤
      p*(Fintype.card E:ℝ)+(1-p)*(x.val.card:ℝ) := by
  simpa using forest_heatbath_touched_rate F p hp hp1 x (fun _=>True) univ x.val
    (fun _ _ _ _ _=>mem_univ _) (fun _ _ h _ _=>h)

omit [Fintype E] [DecidableEq E] in
theorem forest_candidate_incident_count [Fintype V] [DecidableEq V]
    (a b : E→V) (hI : Function.Injective (fun i=>s(a i,b i))) (A : Finset E) (C : Finset V)
    (hA : ∀ e∈A,a e∈C ∨ b e∈C) :
    A.card≤C.card*Fintype.card V := by
  classical
  let f := fun e : E=>if a e∈C then (a e,b e) else (b e,a e)
  have hM (e : E) (he : e∈A) : f e∈C.product (univ : Finset V) := by
    unfold f
    split_ifs with h
    · exact mem_product.mpr ⟨h,mem_univ _⟩
    · exact mem_product.mpr ⟨(hA e he).resolve_left h,mem_univ _⟩
  have hfun (e : E) : s((f e).1,(f e).2)=s(a e,b e) := by
    unfold f
    split_ifs
    · rfl
    · exact Sym2.eq_swap
  have hInj : Set.InjOn f A := by
    intro e _ i _ he
    apply hI
    change s(a e,b e)=s(a i,b i)
    rw [←hfun e,←hfun i,he]
  calc
    A.card = (A.image f).card := (card_image_of_injOn hInj).symm
    _ ≤ (C.product (univ : Finset V)).card := card_le_card (by
      intro z hz
      obtain ⟨e,he,rfl⟩ := mem_image.mp hz
      exact hM e he)
    _ = _ := by change (C ×ˢ (univ : Finset V)).card=_; rw [card_product,card_univ]

/-- Per-component incident edit rate. For additions only the deterministic
candidate host is counted. The occupied deletion count is a separate input,
typically supplied by the size-minus-one identity on a forest component. -/
theorem forest_heatbath_local_component_rate [Fintype V] [DecidableEq V]
    (F : Finset E→Prop) (a b : E→V) (hI : Function.Injective (fun i=>s(a i,b i)))
    (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (x : FeasibleEdgeState E F) (C : Finset V)
    (wanted : FeasibleEdgeState E F→Prop)
    (A B : Finset E)
    (hA : ∀ (y : FeasibleEdgeState E F) e,e∉x.val→y.val=insert e x.val→wanted y→e∈A)
    (hB : ∀ (y : FeasibleEdgeState E F) e,e∈x.val→y.val=x.val.erase e→wanted y→e∈B)
    (hTouch : ∀ e∈A,a e∈C ∨ b e∈C) (hOcc : B.card≤C.card) :
    (∑ y,if wanted y then edgeHeatBathRate p x.val y.val else 0)≤
      (p*(Fintype.card V:ℝ)+1-p)*(C.card:ℝ) := by
  refine (forest_heatbath_touched_rate F p hp hp1 x wanted A B hA hB).trans ?_
  have h1 : (A.card:ℝ)≤(C.card:ℝ)*(Fintype.card V:ℝ) := by
    exact_mod_cast forest_candidate_incident_count a b hI A C hTouch
  have h2 : (B.card:ℝ)≤(C.card:ℝ) := by exact_mod_cast hOcc
  exact (add_le_add (mul_le_mul_of_nonneg_left h1 hp)
    (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp1))).trans_eq (by ring)

end
end JSP960.CriticalQuery.Predictable


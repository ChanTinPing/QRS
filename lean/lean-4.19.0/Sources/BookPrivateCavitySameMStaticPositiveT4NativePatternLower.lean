module

public import BookPrivateCavitySameMStaticPositiveT4NativePatternTriangle
public import BookPrivateCavitySameMStaticPositiveT4NativePatternUpper
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter Reservoir
open scoped BigOperators Topology Classical
noncomputable section

theorem t4_host_map_rank {U V : Type*} [Nonempty U] (f : U↪V)
    (E : Finset (U×U)) (rank : U→ℕ) (hRank : ∀ e∈E,rank e.1<rank e.2) :
    ∃ rank : V→ℕ,∀ e∈E.map (positiveEdgeEmbedding f),rank e.1<rank e.2 := by
  classical
  let g := Function.invFun f
  have hg := Function.leftInverse_invFun f.injective
  refine ⟨fun x=>rank (g x),?_⟩
  intro e he
  obtain ⟨q,hq,rfl⟩ := mem_map.mp he
  change rank (g (f q.1))<rank (g (f q.2))
  unfold g
  rw [hg q.1,hg q.2]
  exact hRank q hq

theorem t4_host_map_adjacency_preimage {U V : Type*} (f : U↪V)
    (E : Finset (U×U)) (Adj : U→U→Prop) (hSym : ∀ x y,Adj x y→Adj y x)
    (hE : ∀ e∈E,Adj e.1 e.2) {x y : V}
    (h : t4UnderlyingAdj (E.map (positiveEdgeEmbedding f)) x y) :
    ∃ u v,f u=x ∧ f v=y ∧ Adj u v := by
  rcases h with h|h
  · obtain ⟨q,hq,he⟩ := mem_map.mp h
    exact ⟨q.1,q.2,congrArg Prod.fst he,congrArg Prod.snd he,hE q hq⟩
  · obtain ⟨q,hq,he⟩ := mem_map.mp h
    exact ⟨q.2,q.1,congrArg Prod.snd he,congrArg Prod.fst he,hSym _ _ (hE q hq)⟩

theorem t4_host_map_triangle_free {U V : Type*} (f : U↪V)
    (E : Finset (U×U)) (Adj : U→U→Prop) (hSym : ∀ x y,Adj x y→Adj y x)
    (hE : ∀ e∈E,Adj e.1 e.2)
    (hT : ∀ x y z,Adj x y→Adj y z→¬Adj x z) :
    ∀ x y z,t4UnderlyingAdj (E.map (positiveEdgeEmbedding f)) x y →
      t4UnderlyingAdj (E.map (positiveEdgeEmbedding f)) y z →
      ¬ t4UnderlyingAdj (E.map (positiveEdgeEmbedding f)) x z := by
  intro x y z hxy hyz hxz
  obtain ⟨a,b,ha,hb,hAB⟩ := t4_host_map_adjacency_preimage f E Adj hSym hE hxy
  obtain ⟨c,d,hc,hd,hCD⟩ := t4_host_map_adjacency_preimage f E Adj hSym hE hyz
  obtain ⟨e,g,he,hg,hEG⟩ := t4_host_map_adjacency_preimage f E Adj hSym hE hxz
  have hBC := f.injective (hb.trans hc.symm)
  have hAE := f.injective (ha.trans he.symm)
  have hDG := f.injective (hd.trans hg.symm)
  subst c
  subst e
  subst g
  exact hT a b d hAB hCD hEG

theorem t4_actual_carrier_pattern_lower
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    {U : Type*} [Nonempty U] (E : Finset (U×U))
    (rank : U→ℕ) (hRank : ∀ e∈E,rank e.1<rank e.2)
    (Adj : U→U→Prop) (hSym : ∀ x y,Adj x y→Adj y x)
    (hE : ∀ e∈E,Adj e.1 e.2) (hT : ∀ x y z,Adj x y→Adj y z→¬Adj x z)
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hk : 2≤E.card) (hK : ((E.card:ℝ)+55)*JSP960.BookJointSurvival.Timeline.sharedCutEta<1/2)
    (η : ℝ) (hη : 0<η) :
    ∀ᶠ i in atTop,∀ f : U↪(W i⊕Bool),
      (1-η)*(t4FreeB^E.card*(Fintype.card (W i⊕Bool):ℝ)^(-(E.card:ℝ)/2))≤
      weightedTest (actualPhysicalStaticMass (W i)) (fun G=>positiveHostHit G.1 (E.map (positiveEdgeEmbedding f))) := by
  filter_upwards [t4_actual_carrier_host_relative hInf E.card hk hK η hη] with i hB
  intro f
  let H := E.map (positiveEdgeEmbedding f)
  have hC : H.card=E.card := card_map _
  have hh := hB H hC (t4_host_map_rank f E rank hRank)
    (fun x y z _ _ _=>t4_host_map_triangle_free f E Adj hSym hE hT x y z)
  let n := Fintype.card (W i)+2
  have hp : 0<(t4Nominal n)^E.card := by unfold t4Nominal n; positivity
  have hLower := (lt_div_iff₀ hp).mp (show 1-η <
    weightedTest (actualPhysicalStaticMass (W i)) (fun G=>positiveHostHit G.1 H)/(t4Nominal n)^E.card by
      linarith only [(abs_lt.mp hh).1])
  rw [t4_free_nominal_pow _ (by omega)] at hLower
  simpa only [Fintype.card_sum,Fintype.card_bool] using hLower.le

end
end JSP960.BookPrivateCavity.SameM

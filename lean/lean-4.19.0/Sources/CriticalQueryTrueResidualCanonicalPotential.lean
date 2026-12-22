module

public import CriticalQueryTrueResidualParentPotential
public import CriticalQueryCanonicalScheduler
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

def siteQueuePotential (φ : V→ℝ) (δ : ℝ) (T : CanonicalCursor V) : ℝ :=
  ((active T.state.queue).map (fun x=>1+δ*φ x/16)).prod

theorem canon_site_parent_slice
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (hk : k≤U.card)
    (p δ : ℝ) (hp : 0≤p) (hδ : 0≤δ) (hRate : (k:ℝ)/U.card≤p)
    (φ : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hRow : ∀ x,p*(∑ y∈neighbors G x,φ y)≤(1-δ/2)*φ x) (x : V) :
    Real.exp (δ^2/256)*sliceMean U k (fun S=>∏ z∈children G x U S,(1+δ*φ z/16))≤
      1+δ*φ x/16 := by
  have hf (z : V) : 0≤δ*φ z/16 := by have := (hφ z).1; positivity
  have hW := residual_weighted_fixed_slice_product_le U (hostHits G x U) k
    (filter_subset _ _) hk (fun z=>δ*φ z/16) hf p hRate
  change sliceMean U k (fun S=>∏ z∈children G x U S,(1+δ*φ z/16))≤_ at hW
  refine (mul_le_mul_of_nonneg_left hW (Real.exp_nonneg _)).trans ?_
  apply le_trans _ (residual_site_mgf_supersolution G p δ hp hδ φ hφ hRow x)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  let B := hostHits G x U
  let f y := 1+p*(δ*φ y/16)
  have hSub : B⊆neighbors G x := filter_subset_filter _ (subset_univ _)
  simp_rw [show ∀ y,1-p+p*(1+δ*φ y/16)=1+p*(δ*φ y/16) from fun _=>by ring]
  change (∏ y∈B,f y)≤∏ y∈neighbors G x,f y
  have h1 (y : V) : 1≤f y := le_add_of_nonneg_right (mul_nonneg hp (hf y))
  have hP : 1≤∏ y∈neighbors G x\B,f y := by
    calc
      1 = ∏ y∈neighbors G x\B,(1:ℝ) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _=>zero_le_one) (fun y _=>h1 y)
  calc
    _ ≤ (∏ y∈neighbors G x\B,f y)*(∏ y∈B,f y) :=
      le_mul_of_one_le_left (prod_nonneg (fun y _=>(zero_le_one : (0:ℝ)≤1).trans (h1 y))) hP
    _ = _ := by rw [←prod_union sdiff_disjoint,sdiff_union_of_subset hSub]

theorem canonical_site_potential_one_step
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (p δ : ℝ) (hp : 0≤p) (hδ : 0≤δ) (hRate : (T.quota:ℝ)/T.state.unseen.card≤p)
    (φ : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hRow : ∀ x,p*(∑ y∈neighbors G x,φ y)≤(1-δ/2)*φ x)
    (x : V) (L : List V) (hQ : T.state.queue.current=x::L) :
    Real.exp (δ^2/256)*
      pathMean (arrivalLaw G (canonicalArrival T)) (fun o=>siteQueuePotential φ δ (canonicalAdvance G T o))≤
      siteQueuePotential φ δ T := by
  classical
  let U := T.state.unseen
  let q := T.quota
  let u (z : V) := 1+δ*φ z/16
  let P := (((active T.state.queue).tail).map u).prod
  have hpU (l : List V) : 0≤(l.map u).prod := by
    induction l with
    | nil => simp
    | cons z l ih =>
      simp only [List.map_cons,List.prod_cons]
      exact mul_nonneg (by unfold u; have := (hφ z).1; positivity) ih
  have hP : 0≤P := hpU _
  have H (S : Finset V) (hS : S∈U.powersetCard q) :
      siteQueuePotential φ δ (canonicalAdvance G T (some (.inl (children G x U S))))=
        P*(∏ z∈children G x U S,u z) := by
    have hs := mem_powersetCard.mp hS
    have hQ' : T.quota=(S∩T.state.unseen).card := by
      rw [inter_eq_left.mpr hs.1]
      exact hs.2.symm
    let H := children G x U S
    have hV : H⊆hostHits G x T.state.unseen ∧ H.card≤T.quota ∧
      T.quota-H.card≤(T.state.unseen\hostHits G x T.state.unseen).card := by
      refine ⟨inter_subset_right,?_⟩
      rw [hQ']
      change (S∩hostHits G x T.state.unseen).card≤(S∩T.state.unseen).card ∧
        (S∩T.state.unseen).card-(S∩hostHits G x T.state.unseen).card≤_
      rw [←intersection_quota_batch S T.state.unseen (hostHits G x T.state.unseen) (filter_subset _ _)]
      exact ⟨card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _)),card_le_card inter_subset_right⟩
    change siteQueuePotential φ δ (canonicalAdvance G T (some (.inl H)))=P*(∏ z∈H,u z)
    simp only [siteQueuePotential,canonicalAdvance,hQ,dite_eq_left hV,actualPop,
      fifo_exact_pop T.state.queue H.toList (by simp [hQ]),List.map_append,List.prod_append]
    change P*(H.toList.map u).prod=P*_
    rw [prod_map_toList]
  have hMean :
    pathMean (arrivalLaw G (canonicalArrival T)) (fun o=>siteQueuePotential φ δ (canonicalAdvance G T o))=
      P*sliceMean U q (fun S=>∏ z∈children G x U S,u z) := by
    simp only [canonicalArrival,hQ,arrivalLaw,pathMean_mapLaw,trueReadSubset,Function.comp_def]
    rw [pathMean_sliceLaw]
    unfold sliceMean
    rw [←mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl H
  rw [hMean]
  have hT : siteQueuePotential φ δ T=P*u x := by
    change ((active T.state.queue).map u).prod=P*u x
    simp only [active,hQ,List.cons_append,List.map_cons,List.prod_cons,P,List.tail_cons]
    ring
  rw [hT]
  rw [show Real.exp (δ^2/256)*(P*sliceMean U q (fun S=>∏ z∈children G x U S,u z))=
    P*(Real.exp (δ^2/256)*sliceMean U q (fun S=>∏ z∈children G x U S,u z)) by ring]
  exact mul_le_mul_of_nonneg_left (canon_site_parent_slice G U q T.valid p δ hp hδ hRate φ hφ hRow x) hP

end
end JSP960.CriticalQuery.FixedSample

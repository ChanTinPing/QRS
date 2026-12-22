module

public import CriticalQueryTrueResidualForestActualRootTransport
public import CriticalQueryActualLateNativeStoppedPhysicalMode
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem forest_physical_hole_components_perron
    (G : SimpleGraph X) [DecidableRel G.Adj] (H : Finset X)
    (s m Δ : ℕ) (hs : 0<s) (hH : 2≤H.card) (hsH : s≤H.card)
    (hOne : 1≤Δ) (hD : ∀ x,(neighbors G x).card≤Δ)
    (δ lam : ℝ) (hδ : 0<δ) (hδ1 : δ≤1)
    (hLoss : ((m*Δ:ℕ):ℝ)≤δ*((H.card:ℝ)-1)/4)
    (ψ : H→ℝ) (hψ : ∀ x,1/2≤ψ x∧ψ x≤2)
    (hev : ∀ x : H,(∑ y : H,forestAdjMatrix G x.val y.val*ψ y)=lam*ψ x)
    (hm : ((s:ℝ)/H.card)*lam≤1-δ) :
    sliceMean H s (fun S=>if ∃ v∈S,m≤(rootedSampleComponent G S v).card then (1:ℝ) else 0)≤
      (s:ℝ)*(1+δ/8)*Real.exp (-(δ^2/256*(m:ℝ))) ∧
    sliceMean H s (fun S=>∑ v∈S,((rootedSampleComponent G S v).card:ℝ)^2)≤
      (s:ℝ)*(16384/δ^3+(s:ℝ)^2*((1+δ/8)*Real.exp (-(δ^2/256*(m:ℝ))))) := by
  let e : (↥H)↪X := ⟨Subtype.val,Subtype.val_injective⟩
  let J := G.comap e
  let : DecidableRel (G.comap e).Adj := fun x y=>inferInstanceAs (Decidable (G.Adj (e x) (e y)))
  let U := (univ : Finset ↥H)
  have hU : U.map e=H := by
    ext x
    simp only [U,mem_map,mem_univ,true_and]
    constructor
    · rintro ⟨z,rfl⟩
      exact z.property
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
  have hC : U.card=H.card := (card_map e).symm.trans (congrArg Finset.card hU)
  have hN : 2≤U.card := by rw [hC]; exact hH
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hs)
  have hk : k+1≤U.card := by rw [hC]; exact hsH
  have hΔ (x : H) : (neighbors J x).card≤Δ := by
    rw [←card_map e]
    apply le_trans (card_le_card ?_) (hD x.val)
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    simp only [neighbors,hostHits,mem_filter,mem_univ,true_and] at hz ⊢
    exact hz
  have hN' : (U.card:ℝ)=(H.card:ℝ) := by exact_mod_cast hC
  have hPsi (x : H) : (∑ y∈neighbors J x,ψ y)=lam*ψ x := by
    unfold neighbors hostHits
    rw [sum_filter]
    simpa only [forestAdjMatrix,J,SimpleGraph.comap_adj,mul_ite,ite_mul,one_mul,zero_mul] using! hev x
  have hRow (x : H) : (((k:ℝ)+1)/U.card)*(∑ y∈neighbors J x,ψ y)≤(1-δ)*ψ x := by
    rw [hPsi,hN',←mul_assoc]
    push_cast at hm
    exact mul_le_mul_of_nonneg_right hm ((by norm_num : (0:ℝ)≤1/2).trans (hψ x).1)
  have hDepl : ((m*Δ:ℕ):ℝ)≤δ*((U.card:ℝ)-1)/4 := by rwa [hN']
  have hMax := true_slice_largest_component_tail J U hN k m Δ hk hOne hΔ δ hδ.le hδ1 hDepl ψ hψ hRow
  have hMoment := forest_slice_sum_root_bound U k hk
    (fun S v=>((rootedSampleComponent J S v).card:ℝ)^2)
    (16384/δ^3+((k:ℝ)+1)^2*((1+δ/8)*Real.exp (-(δ^2/256*(m:ℝ)))))
  have hRoot (v : H) (hv : v∈U) :
      sliceMean (U.erase v) k (fun S=>((rootedSampleComponent J (insert v S) v).card:ℝ)^2)≤
        16384/δ^3+((k:ℝ)+1)^2*((1+δ/8)*Real.exp (-(δ^2/256*(m:ℝ)))) := by
    have hvN : 0<(U.erase v).card := by rw [card_erase_of_mem hv]; omega
    have hStep : ((U.erase v).card:ℝ)+1=(U.card:ℝ) := by exact_mod_cast card_erase_add_one hv
    have hD' : ((m*Δ:ℕ):ℝ)≤δ*((U.erase v).card:ℝ)/4 := by
      rw [show ((U.erase v).card:ℝ)=(U.card:ℝ)-1 by linarith only [hStep]]
      exact hDepl
    have hK : k≤(U.erase v).card := by rw [card_erase_of_mem hv]; omega
    have hR (x : H) : ((k:ℝ)/(U.erase v).card)*(∑ y∈neighbors J x,ψ y)≤(1-δ)*ψ x :=
      (mul_le_mul_of_nonneg_right (exact_sample_root_rate_compare U v k hv hvN hk)
        (sum_nonneg fun y _=>(by norm_num : (0:ℝ)≤1/2).trans (hψ y).1)).trans (hRow x)
    exact true_rooted_component_full_second J U v hv k m Δ hK hOne hΔ δ hδ hδ1 hvN hD' ψ hψ hR
  have hSum := hMoment hRoot
  constructor
  · have ht := forest_slice_largest_component_transport G e U (k+1) m
    rw [hU] at ht
    rw [ht]
    simpa only [Nat.cast_succ] using hMax
  · have ht := forest_slice_component_size_transport G e U (k+1) (fun x=>(x:ℝ)^2)
    rw [hU] at ht
    rw [ht]
    simpa only [Nat.cast_succ] using hSum

#print axioms forest_physical_hole_components_perron
end
end JSP960.CriticalQuery.FixedSample

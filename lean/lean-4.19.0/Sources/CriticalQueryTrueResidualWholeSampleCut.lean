module

public import CriticalQueryTrueResidualRootUnion
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

omit [Fintype V] in
theorem exact_sample_root_rate_compare (U : Finset V) (v : V) (k : ℕ)
    (hv : v∈U) (hN : 0<(U.erase v).card) (hk : k+1≤U.card) :
    (k:ℝ)/(U.erase v).card≤((k:ℝ)+1)/U.card := by
  have h₁ : (0:ℝ)<(U.erase v).card := by exact_mod_cast hN
  have h₂ : (0:ℝ)<U.card := by exact_mod_cast card_pos.mpr ⟨v,hv⟩
  have H : ((U.erase v).card:ℝ)+1=(U.card:ℝ) := by exact_mod_cast card_erase_add_one hv
  have hk' : (k:ℝ)+1≤U.card := by exact_mod_cast hk
  rw [div_le_div_iff₀ h₁ h₂]
  nlinarith only [H,hk']

/-- Conditional late-hole maximum-component bound on the actual exact
sample. The Perron and maximum-degree bounds are for this concrete
host, as is the deterministic n-step depletion budget. -/
theorem true_slice_largest_component_tail
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (hU : 2≤U.card)
    (k n Δ : ℕ) (hk : k+1≤U.card)
    (hOne : 1≤Δ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (δ : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hLoss : ((n*Δ:ℕ):ℝ)≤δ*((U.card:ℝ)-1)/4)
    (φ : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hRow : ∀ x,(((k:ℝ)+1)/U.card)*(∑ y∈neighbors G x,φ y)≤(1-δ)*φ x) :
    sliceMean U (k+1) (fun S=>if ∃ v∈S,n≤(rootedSampleComponent G S v).card then (1:ℝ) else 0)≤
      ((k:ℝ)+1)*(1+δ/8)*Real.exp (-(δ^2/256*(n:ℝ))) := by
  classical
  have hUN : U.Nonempty := card_pos.mp (by omega)
  have H := exact_sample_root_union U k hUN (fun S v=>n≤(rootedSampleComponent G S v).card)
    ((1+δ/8)*Real.exp (-(δ^2/256*(n:ℝ)))) hk
    (fun v hv=>by
      have HE := card_erase_add_one hv
      have hN : 0<(U.erase v).card := by omega
      have hC : ((U.erase v).card:ℝ)+1=(U.card:ℝ) := by exact_mod_cast HE
      have hLoss' : ((n*Δ:ℕ):ℝ)≤δ*((U.erase v).card:ℝ)/4 := by
        simpa only [show ((U.erase v).card:ℝ)=(U.card:ℝ)-1 by linarith only [hC]] using hLoss
      have hk' : k≤(U.erase v).card := by omega
      have hR x : ((k:ℝ)/(U.erase v).card)*(∑ y∈neighbors G x,φ y)≤(1-δ)*φ x := by
        apply le_trans (mul_le_mul_of_nonneg_right (exact_sample_root_rate_compare U v k hv hN hk) _) (hRow x)
        exact sum_nonneg (fun y _=>(by norm_num : (0:ℝ)≤1/2).trans (hφ y).1)
      exact true_rooted_component_size_tail G U v hv k n Δ hk' hOne hΔ δ hδ hδ1 hN hLoss' φ hφ hR)
  exact H.trans_eq (by ring)

end
end JSP960.CriticalQuery.FixedSample

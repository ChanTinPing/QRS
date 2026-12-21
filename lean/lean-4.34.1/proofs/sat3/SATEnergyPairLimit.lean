module

public import SATEnergyPairFinite
public import SATEnergyPairIdentification
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology
open Filter Finset MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport.Pair
open EnergyBridge
variable {d : ℕ} {Γ : SignedReports d}

theorem value_head (s : Finset (Letter d)) :
    value s portPrior Γ = edgeHead Γ s := by
  have he (j : Letter d) (q : Two d) :
      portPrior j / (∏ k : Fin 2,portPrior (dup j k)) *
        ∏ k,(compactPosteriorCoeff (dup j k) (q k) : ℝ) = z j q := by
    unfold z readings dup
    rw [prod_div_distrib,div_mul_eq_mul_div,mul_div_assoc]
  unfold value finiteCost edgeHead
  refine integral_congr_ae (Eventually.of_forall fun q => congrArg cash ?_)
  simp_rw [he]
  exact Finset.sum_attach s (fun j => z j q)

theorem good_head (hb : ∀ b j,posteriorBarycentre (Γ b : Measure _) j = signedActualEdgeLaw d {j})
    {η : ℝ} (hη : 0 < η) :
    ∃ s : Finset (Letter d), (∀ i ∈ s,0 < portPrior i) ∧
      pairCharge Γ - η < value s portPrior Γ + adjust s portPrior (η/2) := by
  have h0 : Tendsto (fun t : Finset (Letter d) => ∑ j ∈ t, portPrior j)
      atTop (𝓝 1) := (prior_sum d)
  have h1 := (edge_limit hb).add
    (((h0.const_sub 1).mul_const (1 + Real.log (η/2))).sub_const (η/2))
  have h2 : pairCharge Γ - η <
      (∫ q,cash (∑' j,z j q) ∂law Γ) + ((1-1)*(1+Real.log (η/2))-η/2) := by
    rw [← pair_eq hb]
    linarith
  obtain ⟨t,ht⟩ := (h1.eventually (lt_mem_nhds h2)).exists
  let s := t.filter (fun j => 0 < portPrior j)
  refine ⟨s,fun _ h => (mem_filter.mp h).2,?_⟩
  have hf : s ⊆ t := filter_subset _ _
  have hz (j : Letter d) (h : j ∈ t) (hn : j ∉ s) : portPrior j = 0 :=
    le_antisymm (le_of_not_gt (fun h' => hn (mem_filter.mpr ⟨h,h'⟩))) (prior_bounds _).1
  have he : edgeHead Γ s = edgeHead Γ t :=
    integral_congr_ae (Eventually.of_forall fun q => congrArg cash
      (sum_subset hf fun j h hn => by simp [z,hz j h hn]))
  rw [value_head,he,adjust,sum_subset hf hz]
  exact ht

variable {I : Type} {F : Filter I}

theorem head_limit (π : I → Letter d → ℝ)
    (hm : ∀ j,Tendsto (fun x => π x j) F (𝓝 (portPrior j))) (hn : ∀ x j,0 ≤ π x j)
    (R : I → SignedReports d) (hr : Tendsto R F (𝓝 Γ))
    (s : Finset (Letter d)) (h : ∀ j ∈ s,0 < portPrior j) (r : ℝ) :
    Tendsto (fun x => value s (π x) (R x) + adjust s (π x) r) F
      (𝓝 (value s portPrior Γ + adjust s portPrior r)) := by
  apply Tendsto.add
  · refine finiteCost_limit F (fun j : ↥s => dup j.val)
      (fun x j => π x j.val / ∏ k : Fin 2,π x (dup j.val k))
      (fun j => portPrior j.val / ∏ k : Fin 2,portPrior (dup j.val k)) ?_ ?_ ?_
      (fun x k => R x (!finTwoEquiv k)) (incoming Γ)
      (fun k => tendsto_pi_nhds.mp hr (!finTwoEquiv k))
    · exact fun j => (hm j.val).div
        (tendsto_finsetProd _ (fun k _ => hm (dup j.val k)))
        (prod_ne_zero_iff.mpr fun _ _ => (h j.val j.property).ne')
    · exact fun j => div_nonneg (prior_bounds _).1 (prod_nonneg fun _ _ => (prior_bounds _).1)
    · exact Eventually.of_forall fun x j => div_nonneg (hn x _) (prod_nonneg fun _ _ => hn x _)
  · exact (((tendsto_finsetSum s (fun j _ => hm j)).const_sub 1).mul_const
      (1 + Real.log r)).sub_const r

#print axioms good_head
#print axioms head_limit
end Response.SATModel.ReverseReport.Pair

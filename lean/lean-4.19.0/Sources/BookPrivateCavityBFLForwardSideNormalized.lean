module

public import RemovalTerminalLawEarlyTrackingBFLOuterBias
public import BookPrivateCavityBFLForwardSideJump
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

set_option maxHeartbeats 1000000 in
/-- Actual side-copy hit bound, reduced to count upper, triangle floor,
live codegree radius, and pin caps on the same graph, with no free
stochastic bias assumption. -/
theorem bflSide_normalized_hit_of_physical_caps
    {j N : ℕ} (F : ForwardSideFan j) (rho : ℕ→Fin N)
    (T : Finset Offer) (stop : TrackingState→Prop)
    (m scale K L r P : ℕ→ℝ) (θ σ a : ℝ) (n : ℕ) (s : TrackingState)
    (h0 : s.index=0) (hθ : 0≤θ) (hσ : |σ|=1)
    (hm : ∀ i,3<m i) (hS : ∀ i,0<scale i)
    (hScale : ∀ i<n,scale (i+1)=scale i*(1-3/m i)^F.edges.card)
    (hK : ∀ i,0≤K i) (hL : ∀ i,0<L i) (hr : ∀ i,0≤r i) (hP : ∀ i,0≤P i)
    (hsmall : ∀ i<n, θ*(3*(j+1)*P i+1)≤scale (i+1))
    (hg : ∀ z,¬stop z → z.index<n →
      σ*rootedExtCount (sideCoreRoster F rho) (sideImageTests F rho) z.graph/scale z.index<a →
      (ordinaryChoices T z.graph ∅).Nonempty →
      z.graph.Nodup ∧ rootedExtCount (sideCoreRoster F rho) (sideImageTests F rho) z.graph≤K z.index ∧
      L z.index≤((ordinaryChoices T z.graph ∅).card:ℝ) ∧
      (∀ e∈z.graph.toFinset,
        |((trackingWedges T z.graph e).card:ℝ)-
          3*((ordinaryChoices T z.graph ∅).card:ℝ)/m z.index|≤r z.index) ∧
      (∀ (pin : Fin (j+1)) (tip : Fin N),
        rootedExtCount (sidePinnedRoster F rho pin tip) (sideImageTests F rho) z.graph≤P z.index)) :
    let k := F.edges.card
    let score := fun z : TrackingState => σ*rootedExtCount (sideCoreRoster F rho) (sideImageTests F rho) z.graph/scale z.index
    let J i := 3*(j+1)*P i+1
    let D i := 3*k*K i/m i+K i*k*r i/L i
    let B i := (K i*(k*r i+(k.choose 2:ℝ))/L i+K i*(k.choose 2:ℝ)*(3/m i)^2)/scale (i+1)
    trackingHit T ∅ (fun z => stop z ∨ n≤z.index)
      (fun z => z.index≤n ∧ a≤score z) n s ≤
      Real.exp (-θ*(a-score s)+ ∑ i∈Finset.range n,(θ*B i+θ^2*J i*D i/(scale (i+1))^2)) := by
  let k := F.edges.card
  let R := sideCoreRoster F rho
  let S := sideImageTests F rho
  let J i := 3*(j+1)*P i+1
  let D i := 3*k*K i/m i+K i*k*r i/L i
  let B i := (K i*(k*r i+(k.choose 2:ℝ))/L i+K i*(k.choose 2:ℝ)*(3/m i)^2)/scale (i+1)
  have hJ (i : ℕ) : 0<J i := by
    dsimp [J]
    have hp := hP i
    positivity
  have hB (i : ℕ) : 0≤B i := by
    dsimp [B]
    have hk := hK i
    have hr' := hr i
    have hL' := hL i
    have hs := hS (i+1)
    positivity
  have hD (i : ℕ) : 0≤D i := by
    dsimp [D]
    have hk := hK i
    have hr' := hr i
    have hm' : 0<m i := by have H := hm i; linarith
    have hL' := hL i
    positivity
  apply rootedExtension_normalized_hit R S T ∅ stop scale J B D θ σ a n s
    h0 hθ hσ hS hJ hB hD hsmall
  intro z hz hi ht ha
  obtain ⟨hnd,hkc,hql,hrow,hpin⟩ := hg z hz hi ht ha
  have he (f) (hf : f∈liveRootedExtensions R S z.graph) : (S f).card=k := by
    have hh := (Finset.mem_filter.mp hf).1
    simp only [R,sideCoreRoster,Finset.mem_filter,Finset.mem_univ,true_and] at hh
    exact Finset.card_image_of_injOn (F.imageTests_injOn _ hh)
  have Hb := rootedExtNormalized_bias_of_codegree R S T z.graph hnd ha (m z.index)
    (scale z.index) (r z.index) (hm _) (hS _) (hr _) k he
    (by intro e he
        have H := abs_le.mp (hrow e he)
        constructor <;> linarith)
  dsimp only at Hb
  rw [←hScale z.index hi] at Hb
  let Q := ((ordinaryChoices T z.graph ∅).card:ℝ)
  let W := rootedExtCount R S z.graph
  have hW : 0≤W := by dsimp [W,rootedExtCount]; positivity
  have hW' : W≤K z.index := hkc
  have hpL := hL z.index
  have hm' : 0≤m z.index := by have H := hm z.index; linarith
  have hcmp (c : ℝ) (hc : 0≤c) : W*c/Q≤K z.index*c/L z.index := by
    have hmul := mul_le_mul_of_nonneg_right hW' hc
    exact (div_le_div_of_nonneg_right hmul (hpL.le.trans hql)).trans
      (div_le_div_of_nonneg_left (mul_nonneg (hK _) hc) hpL hql)
  refine ⟨?_,?_,?_⟩
  · intro u _
    have H := side_actual_deletion_jump_bound F rho z.graph hnd u (P z.index) (hP _)
      (fun pin tip _ => hpin pin tip)
    refine ⟨(rootedExtension_jump_bound R S z.graph hnd u).1,H.trans ?_⟩
    unfold J
    push_cast
    linarith
  · apply Hb.2.trans
    have H := hcmp ((k:ℝ)*r z.index) (by have hr' := hr z.index; positivity)
    rw [show W*(k*r z.index)/Q=W*k*r z.index/Q by ring] at H
    rw [show K z.index*(k*r z.index)/L z.index=K z.index*k*r z.index/L z.index by ring] at H
    have H' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW'
      (by positivity : 0≤3*(k:ℝ))) hm'
    exact add_le_add H' H
  · apply Hb.1.trans
    apply div_le_div_of_nonneg_right _ (hS _).le
    have H := hcmp ((k:ℝ)*r z.index+(k.choose 2:ℝ))
      (by have hr' := hr z.index; positivity)
    have H' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hW' (show (0:ℝ)≤(k.choose 2:ℝ) from Nat.cast_nonneg _)) (sq_nonneg (3/m z.index))
    exact add_le_add H H'

end JSP960.BookPrivateCavity


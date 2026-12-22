module

public import CriticalQueryTrueResidualForestChordActualLeadingFull
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
theorem forest_clean_below_edge_test (G : SimpleGraph X) (t : ForestShape)
    (F : Finset (ForestPosition t×ForestPosition t)) (g : ForestPosition t→X) :
    forestChordCleanTest G t F g≤forestChordEdgesTest G t F g := by
  classical
  unfold forestChordCleanTest
  split
  · rename_i h
    rw [forest_chord_edge_test_ite]
    have he : ∀ x∈F,G.Adj (g x.1) (g x.2) := by
      intro x hx
      have hx' := (forest_clean_implies_parent_clean G t g x.1 x.2 (h x hx)).1.1
      exact hx'
    rw [ite_eq_left he]
  · exact forest_chord_edge_test_nonneg G t F g

/-- A genuinely strongly separated leading witness has its actual clean
probability at the correct multiplicative edge scale. The explicit
cleaning loss is order m b times one atom and m−1 edge probabilities. -/
theorem forest_actual_hom_leading_clean (H : Finset X) (G : SimpleGraph X)
    (c : ForestShape) (bnd L R : ℕ) (hc : c.maxWidth≤bnd)
    (F : Finset (ForestPosition (ForestTop c)×ForestPosition (ForestTop c)))
    (hFar : let M := forestChordEndpointSet (ForestTop c) F
      ∀ i∈M,∀ j∈M,i≠j → j∉forestStepBall (forestTemplateNeighbors (ForestTop c)) i R)
    (hR : 1+8*F.card*L≤R)
    (hDistinct : ∀ x∈F,∀ s,∀ y∈F,∀ t,(x,s)≠(y,t) →
      forestPairSlots Prod.fst Prod.snd x s≠forestPairSlots Prod.fst Prod.snd y t)
    (p δ D : ℝ) (hp : 0<p) (hδ : 0≤δ) (hD : 0<D) (hH : 0<(H.card:ℝ))
    (hPos : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hBranch : ∀ t,t.maxWidth≤bnd+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) t x-1|≤1/32)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (hω' : 4352*ω≤1)
    (hSmall : 2*(H.card:ℝ)*(4352*ω)^L≤1)
    (hSpec : let A := forestAdjMatrix G
      let π := forestHostStationary H A
      let P := forestHostTransition H A
      ∀ g : X→ℝ,forestL2 H π (forestKernelApply H (fun x y=>P x y-π y) g)≤ω*forestL2 H π g)
    (hEdge : let μ := fun k=>forestMarkProb H G (ForestTop c) none k
      ∀ x∈F, |((∑ y∈H,∑ z∈H,μ x.1 y*μ x.2 z*forestAdjMatrix G y z)/p)-1|≤δ) :
    let E := (F.card:ℝ)*δ
    let ρ := (1+2*(H.card:ℝ)*(4352*ω)^L)^(4*F.card)
    |forestCleanJointMass H G (ForestTop c) F-p^F.card| ≤
      p^F.card*(ρ*(1+E+Real.exp E*E^2)-1) +
        (2*F.card*(bnd+2:ℕ):ℝ)*(ρ*((2/(H.card:ℝ))*(p*(1+δ))^(F.card-1))) := by
  classical
  dsimp only
  let t := ForestTop c
  let ρ := (1+2*(H.card:ℝ)*(4352*ω)^L)^(4*F.card)
  let p' := p*(1+δ)
  have hp' : 0≤p' := mul_nonneg hp.le (by linarith)
  have hρ : 0≤ρ := pow_nonneg (by positivity) _
  have hBase := forest_actual_hom_leading_edges H G c bnd L R hc F hFar hR hDistinct p δ D hp hD hH
    hPos hav hdeg hBranch ω hω hω1 hω' hSmall hSpec hEdge
  have hne : H.Nonempty := card_pos.mp (by exact_mod_cast hH)
  have hAllow := forest_allowed_nonempty_from_degree H G hPos
  have hAllow₀ : (forestAllowed H G none).Nonempty := by exact forest_allowed_root_nonempty _ hne
  have hHpos := forest_labelings_pos_of_allowed H G hAllow t none hAllow₀
  have hAtom (z : ForestPosition t) (y : X) (hy : y∈H) :
      forestMarkProb H G t none z y≤2/(H.card:ℝ) := by
    have hM := (forest_mark_actual_marginal_ratio H G D c bnd z hc hD hH hPos hav hHpos hdeg hBranch y hy).2
    refine hM.trans ?_
    have he : forestHostStationary H (forestAdjMatrix G) y=
        (forestHostDegree H (forestAdjMatrix G) y / D)/(H.card:ℝ) := by
      rw [forestHostStationary,hav]; ring
    rw [he,←mul_div_assoc]
    apply (div_le_div_iff_of_pos_right hH).mpr
    linarith [(abs_le.mp (hdeg y hy)).2]
  have hWidth : t.maxWidth≤bnd+1 := by
    simp only [t,ForestShape.maxWidth,ForestShape.width,max_le_iff]
    omega
  have hNb (v : ForestPosition t) : (forestTemplateNeighbors t v).card≤bnd+2 := by
    rw [forest_template_neighbors_card]
    have hv := (forest_max_width_iff_child_width t (bnd+1)).mp hWidth |>.2 v
    split <;> omega
  let E := ρ*((2/(H.card:ℝ))*p'^(F.card-1))
  have hE : 0≤E := mul_nonneg hρ (mul_nonneg (div_nonneg (by norm_num) hH.le) (pow_nonneg hp' _))
  have hEdge' : let μ := fun k=>forestMarkProb H G t none k
      ∀ x∈F, (∑ y∈H,∑ z∈H,μ x.1 y*μ x.2 z*forestAdjMatrix G y z)≤p' := by
    dsimp only
    intro x hx
    have hh := (abs_le.mp (hEdge x hx)).2
    let q := ∑ y∈H,∑ z∈H,forestMarkProb H G t none x.1 y*forestMarkProb H G t none x.2 z*forestAdjMatrix G y z
    change q/p-1≤δ at hh
    have hq : q/p≤1+δ := by linarith only [hh]
    change q≤p*(1+δ)
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp hq
  have hClean := forest_hom_cleaning_bill H G t F (bnd+2) hNb E hE
    (fun tag ht rev z hz=>forest_actual_hom_cleaning_alias_upper H G c bnd L R hc F tag ht rev z hz
      hFar hR hDistinct p' (2/(H.card:ℝ)) D hp' (div_nonneg (by norm_num) hH.le)
      hD hH hPos hav hdeg hBranch ω hω hω1 hω' hSmall hSpec (hAtom z)
      (fun x hx _=>hEdge' x hx))
  have hOrd : forestCleanJointMass H G t F≤forestHomTestMass H G t (forestChordEdgesTest G t F) := by
    rw [←forest_hom_mass_clean]
    exact forest_hom_mass_mono H G t _ _ (forest_clean_below_edge_test G t F)
  calc
    _ = |(forestCleanJointMass H G t F-forestHomTestMass H G t (forestChordEdgesTest G t F))+
        (forestHomTestMass H G t (forestChordEdgesTest G t F)-p^F.card)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by
      rw [abs_of_nonpos (sub_nonpos.mpr hOrd),neg_sub,add_comm]
      exact add_le_add hBase hClean)
end
end JSP960.CriticalQuery.FixedSample

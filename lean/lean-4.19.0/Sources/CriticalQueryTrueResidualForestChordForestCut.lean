module

public import CriticalQueryTrueResidualForestChordActualCutIntegral
public import CriticalQueryTrueResidualForestChordForestMarginal
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]
theorem forest_multicomponent_ancestor_contract (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (t : ForestShape) (b : ℕ) (i : ForestPosition t)
    (k : ℕ) (hk : k+1<(forestMarkSteps t i).length)
    (hc : t.maxWidth≤b) (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hbranch : ∀ s,s.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (v : X→ℝ) :
    let A := forestAdjMatrix G
    let w := forestHostStationary H A
    let P := forestHostTransition H A
    let μ := forestAncestorMarginal H G t none i k
    let ν := forestAncestorMarginal H G t none i (k+1)
    let K := forestPhysicalAncestorKernel H G D t i k
    (∀ g : X→ℝ,forestL2 H w (forestKernelApply H (fun x y=>P x y-w y) g)≤ω*forestL2 H w g) →
    forestExpect H ν v=0 →
    forestExpect H μ (forestKernelApply H K v)=0 ∧
    forestL2 H μ (forestKernelApply H K v)≤4352*ω*forestL2 H ν v := by
  dsimp only
  intro hOp hv
  let A := forestAdjMatrix G
  let w := forestHostStationary H A
  let P := forestHostTransition H A
  let d := forestAncestorBranch t i k
  let C := forestPhysicalAncestorTilt H G D t i k
  let μ := forestAncestorMarginal H G t none i k
  let ν := forestAncestorMarginal H G t none i (k+1)
  have hp : (forestAllowed H G none).Nonempty := by
    exact forest_allowed_root_nonempty _ (card_pos.mp (by exact_mod_cast hN : 0<H.card))
  have hS := forest_labelings_pos_of_allowed H G (forest_allowed_nonempty_from_degree H G hd) t none hp
  have hZ : 0<∑ x∈H,forestHostDegree H A x := by rw [hav]; positivity
  have hP : ∀ x∈H,∀ y∈H,0≤P x y := by
    intro x hx y hy
    apply div_nonneg _ (hd x hx).le
    unfold A forestAdjMatrix
    split <;> norm_num
  have hDB := forest_host_detailed_balance H A (fun x hx y hy=>by
    unfold A forestAdjMatrix
    rw [G.adj_comm]) (fun x hx=>(hd x hx).ne')
  have hd' : d.maxWidth≤b+1 := by
    have h := forest_mark_step_width t i d (by
      rw [show d=forestAncestorBranch t i k from rfl,forest_ancestor_branch_get _ _ _ hk]
      exact List.getElem_mem hk)
    exact h.trans (hc.trans (Nat.le_succ _))
  have hC : ∀ x∈H,(3/4:ℝ)≤C x ∧ C x≤5/4 := by
    intro x hx
    have hh := abs_le.mp (hbranch d hd' x hx)
    change -(1/32:ℝ)≤C x-1 ∧ C x-1≤1/32 at hh
    constructor <;> linarith [hh.1,hh.2]
  change forestExpect H μ (forestKernelApply H (forestTiltedKernel H P C) v)=0 ∧
    forestL2 H μ (forestKernelApply H (forestTiltedKernel H P C) v)≤4352*ω*forestL2 H ν v
  exact forest_chord_actual_step_mix H w μ ν P C v ω hω hω1
    (fun x hx=>div_pos (hd x hx) hZ) (forest_host_stationary_sum H A hZ.ne')
    (forest_mark_sum_one H G _ none _ hS)
    (fun x hx=>forest_forest_marginal_ratio H G D t b hc hD hN hd hav hdeg hbranch x hx _)
    hP (fun x hx=>forest_host_transition_sum H A x (hd x hx).ne')
    (fun x hx y hy=>hDB x y hx hy) hC
    (fun y hy=>forest_real_ancestor_push H G D _ none hp i k y hy hk hD hN hd hav)
    hOp hv


theorem forest_multicomponent_ancestor_endpoint_relative (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (t : ForestShape) (b : ℕ) (i : ForestPosition t) (s k : ℕ)
    (hk : s+k<(forestMarkSteps t i).length)
    (hc : t.maxWidth≤b) (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hbranch : ∀ s,s.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (x y : X) (hx : x∈H) (hy : y∈H) :
    let A := forestAdjMatrix G
    let w := forestHostStationary H A
    let P := forestHostTransition H A
    let μ := fun j=>forestAncestorMarginal H G t none i (s+(k-j))
    let K := fun j=>forestPhysicalAncestorKernel H G D t i (s+(k-(j+1)))
    (∀ g : X→ℝ,forestL2 H w (forestKernelApply H (fun x y=>P x y-w y) g)≤ω*forestL2 H w g) →
    |forestPathEval H K (forestPoint y) k x/μ 0 y-1|≤2*(H.card:ℝ)*(4352*ω)^k := by
  dsimp only
  intro hOp
  let A := forestAdjMatrix G
  let w := forestHostStationary H A
  let P := forestHostTransition H A
  let μ := fun j=>forestAncestorMarginal H G t none i (s+(k-j))
  let K := fun j=>forestPhysicalAncestorKernel H G D t i (s+(k-(j+1)))
  have hH := forest_allowed_nonempty_from_degree H G hd
  have hp : (forestAllowed H G none).Nonempty := by
    exact forest_allowed_root_nonempty _ (card_pos.mp (by exact_mod_cast hN : 0<H.card))
  have hS := forest_labelings_pos_of_allowed H G hH t none hp
  have hPos : ∀ j (z : X),z∈H → 1/(2*(H.card:ℝ))≤μ j z := by
    intro j z hz
    have h := (forest_forest_marginal_ratio H G D t b hc hD hN hd hav hdeg hbranch z hz
      (forestMarkAncestor t i (s+(k-j)))).1
    change (3/4:ℝ)*w z≤μ j z at h
    apply le_trans _ h
    unfold w forestHostStationary
    rw [hav]
    have he : (3/4:ℝ)*(forestHostDegree H A z/((H.card:ℝ)*D))=
        ((3/4:ℝ)*(forestHostDegree H A z/D))/(H.card:ℝ) := by
      field_simp [hN.ne',hD.ne']
    rw [he]
    have hN0 := hN.ne'
    have hf : (1:ℝ)/(2*(H.card:ℝ))=(1/2)/(H.card:ℝ) := by field_simp
    rw [hf]
    apply div_le_div_of_nonneg_right _ hN.le
    have hh := (abs_le.mp (hdeg z hz)).1
    change -(1/32:ℝ) ≤ forestHostDegree H A z/D-1 at hh
    linarith
  have hRow : ∀ j<k,∀ z∈H,∑ y∈H,K j z y=1 := by
    intro j hj z hz
    have hj' : s+(k-(j+1))+1<(forestMarkSteps t i).length := by omega
    let d := forestAncestorBranch t i (s+(k-(j+1)))
    have hd' : d.maxWidth≤b+1 := by
      have h := forest_mark_step_width t i d (by
        rw [show d=forestAncestorBranch t i (s+(k-(j+1))) from rfl,
          forest_ancestor_branch_get _ _ _ hj']
        exact List.getElem_mem hj')
      exact h.trans (hc.trans (Nat.le_succ _))
    let C := forestPhysicalAncestorTilt H G D t i (s+(k-(j+1)))
    have hP : ∀ x∈H,∀ y∈H,0≤P x y := by
      intro x hx y hy
      apply div_nonneg _ (hd x hx).le
      unfold A forestAdjMatrix
      split <;> norm_num
    have hC : ∀ x∈H,1/2≤C x := by
      intro x hx
      have hh := (abs_le.mp (hbranch d hd' x hx)).1
      change -(1/32:ℝ)≤C x-1 at hh
      linarith
    have hf := forest_kernel_tilt_floor H P C hP
      (fun x hx=>forest_host_transition_sum H A x (hd x hx).ne') hC z hz
    change ∑ y∈H,forestTiltedKernel H P C z y=1
    exact forest_tilted_kernel_row H P C z (by linarith)
  have hCt : ∀ j<k,∀ g,forestExpect H (μ j) g=0 →
      forestExpect H (μ (j+1)) (forestKernelApply H (K j) g)=0 ∧
      forestL2 H (μ (j+1)) (forestKernelApply H (K j) g)≤(4352*ω)*forestL2 H (μ j) g := by
    intro j hj g hg
    have hj' : s+(k-(j+1))+1<(forestMarkSteps t i).length := by omega
    have hInd : s+(k-(j+1))+1=s+(k-j) := by omega
    have h := forest_multicomponent_ancestor_contract H G D t b i (s+(k-(j+1))) hj' hc hD hN hd hav hdeg hbranch
        ω hω hω1 g hOp
    rw [hInd] at h
    exact h hg
  have hm : 0<(1:ℝ)/(2*(H.card:ℝ)) := by positivity
  have HH := forest_path_endpoint_relative_prefix H μ K (4352*ω) (1/(2*(H.card:ℝ))) (by positivity) hm k
    (fun j hj z hz=>hm.le.trans (hPos j z hz))
    (fun j hj=>forest_mark_sum_one H G _ none _ hS) hRow hCt x y hx hy (hPos k x hx) (hPos 0 y hy)
  change |forestPathEval H K (forestPoint y) k x/μ 0 y-1|≤_
  rw [div_div_eq_mul_div,div_one,mul_comm] at HH
  exact HH


theorem forest_multicomponent_traced_row_relative (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (t : ForestShape) (b L : ℕ) (hc : t.maxWidth≤b)
    (T : Finset (ForestPosition t)) (C : ForestMarkedChart (ForestPosition t) X)
    (w : ForestPosition t→List (ForestPosition t))
    (hTrace : (forestPhysicalMarkedChart H G t).Traces C H T w)
    (i a : ForestPosition t) (hi : i∈T) (ha : C.parent i=some a) (hL : L≤(w i).length)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hbranch : ∀ t,t.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) t x-1|≤1/32)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (hω' : 4352*ω≤1) (x y : X) (hx : x∈H) (hy : y∈H) :
    let A := forestAdjMatrix G
    let u := forestHostStationary H A
    let P := forestHostTransition H A
    let μ := forestMarkProb H G t none i y
    (∀ g : X→ℝ,forestL2 H u (forestKernelApply H (fun x y=>P x y-u y) g)≤ω*forestL2 H u g) →
    |C.row i (some x) y / μ-1|≤2*(H.card:ℝ)*(4352*ω)^L := by
  dsimp only
  intro hOp
  obtain ⟨hdp,hn,hChain,hRow⟩ := hTrace.1 i hi
  rw [ha] at hChain
  let s := forestPosDepth t a
  let k := (w i).length
  have hLen := forest_actual_trace_length H G t (some a) (some i) (w i) hChain
  change forestPosDepth t i+1=s+1+k at hLen
  have hk : s+k<(forestMarkSteps t i).length := by
    rw [forest_mark_steps_length]
    omega
  rw [hRow,forest_actual_trace_kernel H G D t i a (w i) hn hChain x y hx hy hD hN hd hav]
  have hr := forest_multicomponent_ancestor_endpoint_relative H G D t b i s k hk hc hD hN hd hav
    hdeg hbranch ω hω hω1 x y hx hy hOp
  have he : s+(k-0)=forestPosDepth t i := by omega
  change |_ /forestAncestorMarginal H G t none i (s+(k-0)) y-1|≤_ at hr
  rw [he,forestAncestorMarginal,forest_mark_ancestor_last] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) hω' hL) (by positivity))


theorem forest_multicomponent_all_long_cut_relative (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (t : ForestShape) (b L : ℕ) (hc : t.maxWidth≤b)
    (T J : Finset (ForestPosition t)) (C : ForestMarkedChart (ForestPosition t) X)
    (w : ForestPosition t→List (ForestPosition t))
    (hC : C.Valid H T (forestPosDepth t))
    (hTrace : (forestPhysicalMarkedChart H G t).Traces C H T w)
    (hJ : ∀ i∈J, i∈T ∧ (∃ a,C.parent i=some a) ∧ L≤(w i).length)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hbranch : ∀ t,t.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) t x-1|≤1/32)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (hω' : 4352*ω≤1)
    (hsmall : 2*(H.card:ℝ)*(4352*ω)^L≤1)
    (Q : (ForestPosition t→X)→ℝ) (U : Finset (ForestPosition t→X))
    (hU : ∀ f∈U,∀ i,f i∈H) (hQ : ∀ f∈U,0≤Q f) :
    let A := forestAdjMatrix G
    let π := forestHostStationary H A
    let P := forestHostTransition H A
    let μ := fun i=>forestMarkProb H G t none i
    let B := C.cut J μ
    let ε := 2*(H.card:ℝ)*(4352*ω)^L
    (∀ g : X→ℝ,forestL2 H π (forestKernelApply H (fun x y=>P x y-π y) g)≤ω*forestL2 H π g) →
    B.Valid H T (forestPosDepth t) ∧
    (1-ε)^T.card*(∑ f∈U,forestChartWeighted B T none Q f) ≤
      (∑ f∈U,forestChartWeighted C T none Q f) ∧
    (∑ f∈U,forestChartWeighted C T none Q f) ≤
      (1+ε)^T.card*(∑ f∈U,forestChartWeighted B T none Q f) := by
  classical
  dsimp only
  intro hOp
  let μ := fun i=>forestMarkProb H G t none i
  have hH := forest_allowed_nonempty_from_degree H G hd
  have hp : (forestAllowed H G none).Nonempty := by
    exact forest_allowed_root_nonempty _ (card_pos.mp (by exact_mod_cast hN : 0<H.card))
  have hS := forest_labelings_pos_of_allowed H G hH t none hp
  have hZ : 0<∑ x∈H,forestHostDegree H (forestAdjMatrix G) x := by rw [hav]; positivity
  have hμ : ∀ i x,x∈H → 0<μ i x := by
    intro i x hx
    have hm := (forest_forest_marginal_ratio H G D t b hc hD hN hd hav hdeg hbranch x hx i).1
    exact (mul_pos (by norm_num : (0:ℝ)<3/4) (div_pos (hd x hx) hZ)).trans_le hm
  have hC0 : ∀ i∈T,∀ p y,0≤C.row i p y := by
    intro i hi p y
    rw [(hTrace.1 i hi).2.2.2]
    apply forest_chart_path_row_nonneg
    intro i q z
    change 0≤forestRawMarkRow H G (forestPosChildShape t i) q z
    unfold forestRawMarkRow
    by_cases h : z∈forestAllowed H G q
    · rw [ite_eq_left h]
      exact div_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun _ _=>Nat.cast_nonneg _))
    · rw [ite_eq_right h]
  refine ⟨forest_chart_cut_valid C H T J μ (forestPosDepth t) hC
    (fun i _ _=>forest_mark_sum_one H G _ none i hS),?_⟩
  refine forest_chart_cut_relative C T J μ none Q U (2*(H.card:ℝ)*(4352*ω)^L) (by positivity) hsmall hQ
    (fun f hf i hi=>hC0 i hi _ _) (fun f hf i hi hJ=>hμ i (f i) (hU f hf i)) ?_
  intro f hf i hi hiJ
  obtain ⟨_,⟨a,ha⟩,hL⟩ := hJ i hiJ
  unfold ForestMarkedChart.factor
  rw [ha]
  exact forest_multicomponent_traced_row_relative H G D t b L hc T C w hTrace i a hi ha hL hD hN hd hav
    hdeg hbranch ω hω hω1 hω' (f a) (f i) (hU f hf a) (hU f hf i) hOp


theorem forest_multicomponent_cut_integral_relative (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (t : ForestShape) (b L : ℕ) (hc : t.maxWidth≤b)
    (T J : Finset (ForestPosition t)) (C : ForestMarkedChart (ForestPosition t) X)
    (w : ForestPosition t→List (ForestPosition t))
    (hC : C.Valid H T (forestPosDepth t))
    (hTrace : (forestPhysicalMarkedChart H G t).Traces C H T w)
    (hJ : ∀ i∈J, i∈T ∧ (∃ a,C.parent i=some a) ∧ L≤(w i).length)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hbranch : ∀ t,t.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) t x-1|≤1/32)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (hω' : 4352*ω≤1)
    (hsmall : 2*(H.card:ℝ)*(4352*ω)^L≤1)
    (Q : (ForestPosition t→X)→ℝ)
    (Z : List (ForestPosition t)) (hZ : Z.Nodup)
    (hQ : ∀ f : ForestPosition t→X,(∀ i,f i∈H) → 0≤Q f)
    (f : ForestPosition t→X) (hf : ∀ i,f i∈H) :
    let A := forestAdjMatrix G
    let π := forestHostStationary H A
    let P := forestHostTransition H A
    let μ := fun i=>forestMarkProb H G t none i
    let B := C.cut J μ
    let ε := 2*(H.card:ℝ)*(4352*ω)^L
    (∀ g : X→ℝ,forestL2 H π (forestKernelApply H (fun x y=>P x y-π y) g)≤ω*forestL2 H π g) →
    B.Valid H T (forestPosDepth t) ∧
    (1-ε)^T.card*(forestChartIntegrate H Z (forestChartWeighted B T none Q) f) ≤
      forestChartIntegrate H Z (forestChartWeighted C T none Q) f ∧
    forestChartIntegrate H Z (forestChartWeighted C T none Q) f ≤
      (1+ε)^T.card*(forestChartIntegrate H Z (forestChartWeighted B T none Q) f) := by
  classical
  dsimp only
  intro hOp
  let U := forestChartCompletions H Z f
  have hHost : ∀ g∈U,∀ i,g i∈H := by
    intro g hg i
    have h := (forest_chart_completions_mem H Z f g).mp hg i
    by_cases hi : i∈Z
    · simpa [hi] using h
    · simp only [hi,ite_false] at h
      rw [h]
      exact hf i
  simp only [forest_chart_integrate_eq_sum H Z hZ]
  exact forest_multicomponent_all_long_cut_relative H G D t b L hc T J C w hC hTrace hJ
    hD hN hd hav hdeg hbranch ω hω hω1 hω' hsmall Q U hHost (fun g hg=>hQ g (hHost g hg)) hOp
end
end JSP960.CriticalQuery.FixedSample


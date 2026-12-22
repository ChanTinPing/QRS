module

public import CriticalQueryTrueResidualForestChordLaterRead
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The precise variance-scale bound for the actual marked law relative
to the uniform host. The same bound applies after arbitrary rerooting,
with one extra offspring slot rather than a component-size cost. -/
theorem forest_actual_mark_density_l2 (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c : ForestShape) (b : ℕ) (i : ForestPosition (ForestTop c)) (hc : c.maxWidth≤b)
    (η U T d M : ℝ) (hU : 0≤U) (hM : 0≤M) (hT : 0≤T)
    (hBudget : η+(b+1:ℕ)*U≤T) (hsmall : T+Real.exp T*T^2≤1/2)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D) :
    let A := forestAdjMatrix G
    let u := fun _ : X=>1/(H.card:ℝ)
    let w := forestHostStationary H A
    let P := forestHostTransition H A
    let phi := forestHostField H A D
    (∀ t,t.maxWidth≤b+1 → ∀ x∈H,|phi t x-1|≤η) →
    (∀ t,t.maxWidth≤b+1 → forestL2 H u (fun x=>phi t x-1)≤d) →
    (∀ t,t.maxWidth≤b+1 → ∀ x∈H,|forestBranchMessage H w P phi t x|≤U) →
    (∀ t,t.maxWidth≤b+1 → forestL2 H u (forestBranchMessage H w P phi t)≤M) →
    forestL2 H u (fun x=>(H.card:ℝ)*forestMarkProb H G (ForestTop c) none i x-1) ≤
      2*(1+Real.exp T*T)*(d+(b+1:ℕ)*M) := by
  classical
  dsimp only
  intro hφ hφL hmsg hmsgL
  let n := b+1
  let A := forestAdjMatrix G
  let u := fun _ : X=>1/(H.card:ℝ)
  let w := forestHostStationary H A
  let P := forestHostTransition H A
  let phi := forestHostField H A D
  have hu : ∑ x∈H,u x=1 := by simp [u,hN.ne']
  have hu0 : ∀ x∈H,0≤u x := fun x hx=>by positivity
  have hH := forest_allowed_nonempty_from_degree H G hd
  have hp : (forestAllowed H G none).Nonempty := by
    classical
    unfold forestAllowed
    obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast hN : 0<H.card)
    exact ⟨x,mem_filter.mpr ⟨hx,True.intro⟩⟩
  have hS := forest_labelings_pos_of_allowed H G hH (ForestTop c) none hp
  obtain ⟨c',E,hE,hmark⟩ := forest_mark_reroot c i
  have hWidth : c'.maxWidth≤n := forest_top_reroot_width c c' b E hE hc
  have hTot := forest_hom_reroot_total_count H G _ _ E hE i
  let v : ForestOccurrence n := (⟨c',hWidth⟩,0)
  let child := forestOccurrenceChildren n v
  let m := fun j : ForestOccurrence n=>forestBranchMessage H w P phi j.1.val
  let B := forestBranchPsi H w P phi c'
  have hB : ∀ x,B x=(1+(phi c' x-1))*(∏ j∈child,(1+m j x)) := by
    intro x
    change _=(1+(phi c' x-1))*(∏ j∈forestOccurrenceChildren n v,(1+forestBranchMessage H w P phi j.1.val x))
    rw [forestOccurrence_children_prod n v (fun t=>1+forestBranchMessage H w P phi t x)]
    unfold B forestBranchPsi
    change phi c' x*(forestScaled H w P phi c').2 x=
      (1+(phi c' x-1))*(c'.childList.map (fun t=>1+forestBranchMessage H w P phi t x)).prod
    rw [forest_child_messages_exact,add_sub_cancel]
  have hsize : ∀ x∈H, |phi c' x-1|+∑ j∈child,|m j x|≤T := by
    intro x hx
    have hm : (∑ j∈child,|m j x|)≤(n:ℝ)*U := by
      calc
        _ ≤ ∑ j∈child,U := sum_le_sum (fun j hj=>hmsg j.1.val j.1.property x hx)
        _ = (child.card:ℝ)*U := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast forestOccurrence_children_card n v) hU
    exact (add_le_add (hφ c' hWidth x hx) hm).trans hBudget
  have hfL := forest_product_mark_l2 H u child m (fun x=>phi c' x-1) T hT hu0 hu hsize hsmall
  have hExpr : (fun x=>(1+(phi c' x-1))*(∏ j∈child,(1+m j x)))=B := funext (fun x=>(hB x).symm)
  rw [hExpr] at hfL
  have hn : (∑ j∈child,forestL2 H u (m j))≤(n:ℝ)*M := by
    calc
      _ ≤ ∑ j∈child,M := sum_le_sum (fun j hj=>hmsgL j.1.val j.1.property)
      _ = (child.card:ℝ)*M := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast forestOccurrence_children_card n v) hM
  have hL : ∀ x∈H,(H.card:ℝ)*forestMarkProb H G (ForestTop c) none i x=B x/forestExpect H u B := by
    intro x hx
    have he := forest_hom_reroot_count H G _ _ E hE i x
    rw [hmark] at he
    unfold forestMarkProb forestMarkCount
    rw [he,hTot]
    exact forest_actual_root_density H G D c' .nil hD hN hd hav (hTot ▸ hS) x hx
  have he : forestL2 H u (fun x=>(H.card:ℝ)*forestMarkProb H G (ForestTop c) none i x-1)=
      forestL2 H u (fun x=>B x/forestExpect H u B-1) := by
    unfold forestL2 forestExpect
    congr 1
    apply sum_congr rfl
    intro x hx
    change u x*((H.card:ℝ)*forestMarkProb H G (ForestTop c) none i x-1)^2 =
      u x*(B x/forestExpect H u B-1)^2
    rw [hL x hx]
  change forestL2 H u _≤_
  rw [he]
  exact hfL.trans (mul_le_mul_of_nonneg_left (add_le_add (hφL c' hWidth) hn) (by positivity))

omit [Fintype X] [DecidableEq X] in
theorem forest_physical_independent_edge_relative (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (f g : X→ℝ) (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (ω E : ℝ) (hω : 0≤ω) (hE : 0≤E) :
    let A := forestAdjMatrix G
    let u := fun _ : X=>1/(H.card:ℝ)
    let w := forestHostStationary H A
    let P := forestHostTransition H A
    let d := forestL2 H u (fun x=>forestHostDegree H A x/D-1)
    (∀ h : X→ℝ,forestL2 H w (forestKernelApply H (fun x y=>P x y-w y) h)≤ω*forestL2 H w h) →
    forestExpect H u f=1 → forestExpect H u g=1 →
    forestL2 H u (fun x=>f x-1)≤E → forestL2 H u (fun x=>g x-1)≤E →
    |((∑ x∈H,∑ y∈H,(f x/(H.card:ℝ))*(g y/(H.card:ℝ))*A x y)/(D/(H.card:ℝ)))-1|≤
      2*d*E+d^2*E^2+4*ω*E^2 := by
  classical
  dsimp only
  intro hOp hf hg hfL hgL
  let A := forestAdjMatrix G
  let u := fun _ : X=>1/(H.card:ℝ)
  let w := forestHostStationary H A
  let P := forestHostTransition H A
  let z := fun x=>forestHostDegree H A x/D
  let d := forestL2 H u (fun x=>z x-1)
  let k := D/(H.card:ℝ)
  have hk : 0<k := div_pos hD hN
  have hZ : 0<∑ x∈H,forestHostDegree H A x := by rw [hav]; positivity
  have hu : ∑ x∈H,u x=1 := by simp [u,hN.ne']
  have hw := forest_host_stationary_sum H A hZ.ne'
  have hu0 : ∀ x∈H,0≤u x := fun x hx=>by positivity
  have hw0 : ∀ x∈H,0≤w x := fun x hx=>(div_pos (hd x hx) hZ).le
  have hz : ∀ x∈H,w x=u x*z x := by
    intro x hx
    unfold w z u forestHostStationary
    rw [hav]
    field_simp [hD.ne',hN.ne']
  have hw2 : ∀ x∈H,w x≤2*u x := by
    intro x hx
    rw [hz x hx,mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (hu0 x hx)
    have he := (abs_le.mp (hdeg x hx)).2
    change z x-1≤1/32 at he
    linarith
  have hs := forest_host_stationary_exact H A (fun x hx y hy=>by unfold A forestAdjMatrix; rw [G.adj_comm])
    (fun x hx=>(hd x hx).ne')
  have hr := forest_independent_chord_leading H w u z P f g ω hu hw hz hu0 hw0 hf hg
    (fun x hx=>forest_host_transition_sum H A x (hd x hx).ne') hs hOp
  have hc (f : X→ℝ) : forestL2 H w (fun x=>f x-1)≤2*forestL2 H u (fun x=>f x-1) := by
    apply (forest_l2_weight_domination H w u _ 2 (by norm_num) hw2).trans
    exact mul_le_mul_of_nonneg_right (by apply Real.sqrt_le_iff.mpr; norm_num : Real.sqrt (2:ℝ)≤2) (Real.sqrt_nonneg _)
  have hD0 : 0≤d := Real.sqrt_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hfL hD0
  have h2 := mul_le_mul_of_nonneg_left hgL hD0
  have hF : 0≤d*forestL2 H u (fun x=>f x-1) := mul_nonneg hD0 (Real.sqrt_nonneg _)
  have hG : 0≤d*forestL2 H u (fun x=>g x-1) := mul_nonneg hD0 (Real.sqrt_nonneg _)
  have h3 := mul_le_mul h1 h2 hG (mul_nonneg hD0 hE)
  have h4' := mul_le_mul_of_nonneg_left ((hc f).trans (mul_le_mul_of_nonneg_left hfL (by norm_num))) hω
  have h5' := (hc g).trans (mul_le_mul_of_nonneg_left hgL (by norm_num))
  have h4 := mul_le_mul h4' h5' (Real.sqrt_nonneg _) (by positivity : 0≤ω*(2*E))
  have hphys := forest_independent_chord_probability H A D f g hD.ne' hN.ne' hav (fun x hx=>(hd x hx).ne')
  change |((∑ x∈H,∑ y∈H,(f x/(H.card:ℝ))*(g y/(H.card:ℝ))*A x y)/k)-1|≤_
  rw [hphys,mul_div_cancel_left₀ _ hk.ne']
  refine hr.trans ?_
  change d*forestL2 H u (fun x=>f x-1)+d*forestL2 H u (fun x=>g x-1)+
    (d*forestL2 H u (fun x=>f x-1))*(d*forestL2 H u (fun x=>g x-1))+
    ω*forestL2 H w (fun x=>f x-1)*forestL2 H w (fun x=>g x-1) ≤ 2*d*E+d^2*E^2+4*ω*E^2
  have hh := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
  exact hh.trans_eq (by ring)

/-- The genuine leading-chord rate between separate cut pieces: two
actual mark marginals yield physical edge density with only
variance-level relative error. -/
theorem forest_independent_actual_marks_relative (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c c' : ForestShape) (b : ℕ)
    (i : ForestPosition (ForestTop c)) (j : ForestPosition (ForestTop c'))
    (hc : c.maxWidth≤b) (hc' : c'.maxWidth≤b)
    (η U T d M : ℝ) (hU : 0≤U) (hM : 0≤M) (hT : 0≤T) (hd0 : 0≤d)
    (hBudget : η+(b+1:ℕ)*U≤T) (hsmall : T+Real.exp T*T^2≤1/2)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (ω : ℝ) (hω : 0≤ω) :
    let A := forestAdjMatrix G
    let u := fun _ : X=>1/(H.card:ℝ)
    let w := forestHostStationary H A
    let P := forestHostTransition H A
    let phi := forestHostField H A D
    let F := forestMarkProb H G (ForestTop c) none i
    let S := forestMarkProb H G (ForestTop c') none j
    let E := 2*(1+Real.exp T*T)*(d+(b+1:ℕ)*M)
    let e := forestL2 H u (fun x=>forestHostDegree H A x/D-1)
    (∀ h : X→ℝ,forestL2 H w (forestKernelApply H (fun x y=>P x y-w y) h)≤ω*forestL2 H w h) →
    (∀ t,t.maxWidth≤b+1 → ∀ x∈H,|phi t x-1|≤η) →
    (∀ t,t.maxWidth≤b+1 → forestL2 H u (fun x=>phi t x-1)≤d) →
    (∀ t,t.maxWidth≤b+1 → ∀ x∈H,|forestBranchMessage H w P phi t x|≤U) →
    (∀ t,t.maxWidth≤b+1 → forestL2 H u (forestBranchMessage H w P phi t)≤M) →
    |((∑ x∈H,∑ y∈H,F x*S y*A x y)/(D/(H.card:ℝ)))-1|≤2*e*E+e^2*E^2+4*ω*E^2 := by
  classical
  dsimp only
  intro hOp hφ hφL hmsg hmsgL
  let F := forestMarkProb H G (ForestTop c) none i
  let S := forestMarkProb H G (ForestTop c') none j
  let f := fun x=>(H.card:ℝ)*F x
  let g := fun x=>(H.card:ℝ)*S x
  let E := 2*(1+Real.exp T*T)*(d+(b+1:ℕ)*M)
  have hE : 0≤E := by unfold E; positivity
  have hH := forest_allowed_nonempty_from_degree H G hd
  have hp : (forestAllowed H G none).Nonempty := by
    classical
    unfold forestAllowed
    obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast hN : 0<H.card)
    exact ⟨x,mem_filter.mpr ⟨hx,True.intro⟩⟩
  have hf : forestExpect H (fun _=>1/(H.card:ℝ)) f=1 := by
    unfold forestExpect f
    have he : (∑ x∈H,1/(H.card:ℝ)*((H.card:ℝ)*F x))=∑ x∈H,F x := by
      exact sum_congr rfl (fun x hx=>by rw [←mul_assoc,div_mul_cancel₀ _ hN.ne',one_mul])
    rw [he]
    exact forest_mark_sum_one H G _ none i (forest_labelings_pos_of_allowed H G hH _ none hp)
  have hg : forestExpect H (fun _=>1/(H.card:ℝ)) g=1 := by
    unfold forestExpect g
    have he : (∑ x∈H,1/(H.card:ℝ)*((H.card:ℝ)*S x))=∑ x∈H,S x := by
      exact sum_congr rfl (fun x hx=>by rw [←mul_assoc,div_mul_cancel₀ _ hN.ne',one_mul])
    rw [he]
    exact forest_mark_sum_one H G _ none j (forest_labelings_pos_of_allowed H G hH _ none hp)
  have hfL := forest_actual_mark_density_l2 H G D c b i hc η U T d M hU hM hT hBudget
    hsmall hD hN hd hav hφ hφL hmsg hmsgL
  have hgL := forest_actual_mark_density_l2 H G D c' b j hc' η U T d M hU hM hT hBudget
    hsmall hD hN hd hav hφ hφL hmsg hmsgL
  have h := forest_physical_independent_edge_relative H G D f g hD hN hd hav hdeg ω E hω hE hOp hf hg hfL hgL
  have hS : (∑ x∈H,∑ y∈H,(f x/(H.card:ℝ))*(g y/(H.card:ℝ))*forestAdjMatrix G x y)=
      ∑ x∈H,∑ y∈H,F x*S y*forestAdjMatrix G x y := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    dsimp [f,g]
    rw [mul_div_cancel_left₀ _ hN.ne',mul_div_cancel_left₀ _ hN.ne']
  rw [hS] at h
  exact h

end
end JSP960.CriticalQuery.FixedSample


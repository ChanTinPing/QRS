module

public import CriticalQueryTrueResidualForestChordMarkedL2
public import CriticalQueryTrueResidualForestChordForestMarginal
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]
theorem forest_multicomponent_mark_density_l2 (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (t : ForestShape) (b : ℕ) (i : ForestPosition t) (hWidth : t.maxWidth≤b)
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
    forestL2 H u (fun x=>(H.card:ℝ)*forestMarkProb H G t none i x-1) ≤
      2*(1+Real.exp T*T)*(d+(b+1:ℕ)*M) := by
  dsimp only
  intro hφ hφL hmsg hmsgL
  have hP := forest_allowed_nonempty_from_degree H G hd
  have hnone : (forestAllowed H G none).Nonempty := by
    classical
    unfold forestAllowed
    obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast hN : 0<H.card)
    exact ⟨x,mem_filter.mpr ⟨hx,True.intro⟩⟩

  induction t with
  | nil => exact nomatch i
  | cons c s ic ih =>
    have hc := (max_le_iff.mp (max_le_iff.mp hWidth).2).1
    have hs := (max_le_iff.mp (max_le_iff.mp hWidth).2).2
    have hC := forest_labelings_pos_of_allowed H G hP (ForestTop c) none hnone
    have hS := forest_labelings_pos_of_allowed H G hP s none hnone
    rcases i with a|i
    · have he : (fun x=>(H.card:ℝ)*forestMarkProb H G (.cons c s) none (.inl a) x-1)=
          (fun x=>(H.card:ℝ)*forestMarkProb H G (ForestTop c) none (.inl a) x-1) := by
        funext x
        rw [(forest_split_component_mark H G c s none x hC hS).1 a]
      rw [he]
      exact forest_actual_mark_density_l2 H G D c b (.inl a) hc η U T d M hU hM hT hBudget
        hsmall hD hN hd hav hφ hφL hmsg hmsgL
    · rcases i with a|i
      · have he : (fun x=>(H.card:ℝ)*forestMarkProb H G (.cons c s) none (.inr (.inl a)) x-1)=
            (fun x=>(H.card:ℝ)*forestMarkProb H G (ForestTop c) none (.inr (.inl a)) x-1) := by
          funext x
          rw [(forest_split_component_mark H G c s none x hC hS).2.1 a]
        rw [he]
        exact forest_actual_mark_density_l2 H G D c b (.inr (.inl a)) hc η U T d M hU hM hT hBudget
          hsmall hD hN hd hav hφ hφL hmsg hmsgL
      · have he : (fun x=>(H.card:ℝ)*forestMarkProb H G (.cons c s) none (.inr (.inr i)) x-1)=
            (fun x=>(H.card:ℝ)*forestMarkProb H G s none i x-1) := by
          funext x
          rw [(forest_split_component_mark H G c s none x hC hS).2.2 i]
        rw [he]
        exact ih i hs

theorem forest_independent_multicomponent_marks_relative (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c c' : ForestShape) (b : ℕ)
    (i : ForestPosition c) (j : ForestPosition c')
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
    let F := forestMarkProb H G c none i
    let S := forestMarkProb H G c' none j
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
  let F := forestMarkProb H G c none i
  let S := forestMarkProb H G c' none j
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
  have hfL := forest_multicomponent_mark_density_l2 H G D c b i hc η U T d M hU hM hT hBudget
    hsmall hD hN hd hav hφ hφL hmsg hmsgL
  have hgL := forest_multicomponent_mark_density_l2 H G D c' b j hc' η U T d M hU hM hT hBudget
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


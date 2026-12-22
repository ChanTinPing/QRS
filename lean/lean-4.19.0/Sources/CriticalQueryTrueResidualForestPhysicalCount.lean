module

public import CriticalQueryTrueResidualForestPhysicalMessages
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- Actual normalized hom counts: one variance-scale normalizer per vertex.
The root's inverse-degree correction cancels one power when the root has
children and is exact when it is isolated. -/
theorem forest_physical_count_log_of_messages (H : Finset X) (A : X→X→ℝ) (D : ℝ)
    (t : ForestShape) (b : ℕ) (η U T Dtilt M v : ℝ)
    (hD : 0<D) (hN : 0<(H.card:ℝ)) (hU : 0≤U) (hM : 0≤M)
    (hA0 : ∀ x ∈ H,∀ y ∈ H,0≤A x y) (hSym : ∀ x ∈ H,∀ y ∈ H,A x y=A y x)
    (hav : ∑ x ∈ H,forestHostDegree H A x=(H.card:ℝ)*D)
    (hd : ∀ x ∈ H,0<forestHostDegree H A x) (ht : t.maxWidth≤b) :
    let w := forestHostStationary H A
    let P := forestHostTransition H A
    let phi := forestHostField H A D
    let m := forestBranchMessage H w P phi
    let d := fun (k : ℕ) x=>(forestHostDegree H A x/D)^k-1
    let q := v+Real.exp T*(Dtilt+(b:ℝ)*M)^2
    (∀ k≤b,∀ x ∈ H,|d k x|≤η) →
    (∀ k≤b,forestL2 H w (d k)≤Dtilt) →
    (∀ k≤b,|forestExpect H w (d k)|≤v) →
    (∀ c,c.maxWidth≤b → (∀ x ∈ H,|m c x|≤U) ∧ forestL2 H w (m c)≤M) →
    η+(b:ℝ)*U≤T → T+Real.exp T*T^2≤1/2 →
    |Real.log ((∑ x ∈ H,forestHostHom H A t x)/((H.card:ℝ)*D^t.mass))|≤
      (t.mass:ℝ)*(2*q)+2*q := by
  classical
  dsimp only
  intro hdSup hdL hdMean hm hT hsmall
  let w := forestHostStationary H A
  let P := forestHostTransition H A
  let phi := forestHostField H A D
  let m := forestBranchMessage H w P phi
  let d := fun (k : ℕ) x=>(forestHostDegree H A x/D)^k-1
  let q := v+Real.exp T*(Dtilt+(b:ℝ)*M)^2
  have hZ : 0<∑ y ∈ H,forestHostDegree H A y := by rw [hav]; positivity
  have hw : ∀ x ∈ H,0≤w x := fun x hx=>div_nonneg (hd x hx).le hZ.le
  have hw1 := forest_host_stationary_sum H A hZ.ne'
  have hnorm : ∀ a : ForestOccurrence b,∀ k≤b,
      let C := forestOccurrenceChildren b a
      let z := forestExpect H w (fun x=>(1+d k x)*∏ u ∈ C,(1+m u.1.val x))
      1/2≤z ∧ |z-1|≤q := by
    intro a k hk
    dsimp only
    let C := forestOccurrenceChildren b a
    have hC := forestOccurrence_children_card b a
    have hsize : ∀ x ∈ H,|d k x|+∑ u ∈ C,|m u.1.val x|≤T := by
      intro x hx
      have hsum : (∑ u ∈ C,|m u.1.val x|) ≤ (b:ℝ)*U := by
        calc
          _ ≤ ∑ u ∈ C,U := sum_le_sum (fun u hu=>(hm u.1.val u.1.property).1 x hx)
          _ = (C.card:ℝ)*U := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hU
      exact (add_le_add (hdSup k hk x hx) hsum).trans hT
    have hf := forest_degree_product_mean_floor H w C (fun u=>m u.1.val) (d k) T hw hw1 hsize hsmall
    use hf
    have hmean : ∀ u ∈ C,forestExpect H w (m u.1.val)=0 := by
      intro u hu
      unfold m forestBranchMessage
      apply forest_message_mean_zero H w P _ hw1
        (forest_host_stationary_exact H A hSym (fun y hy=>(hd y hy).ne'))
      have hps : forestExpect H w (forestBranchPsi H w P phi u.1.val) ≥ 1/2 := by
        let C' := forestOccurrenceChildren b u
        have hK := u.1.val.width_le_max.trans u.1.property
        have hh : ∀ x ∈ H, |d u.1.val.width x|+∑ j ∈ C',|m j.1.val x|≤T := by
          intro x hx
          have hsum : (∑ j ∈ C',|m j.1.val x|) ≤ (b:ℝ)*U := by
            calc
              _ ≤ ∑ j ∈ C',U := sum_le_sum (fun j hj=>(hm j.1.val j.1.property).1 x hx)
              _ = (C'.card:ℝ)*U := by simp
              _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast forestOccurrence_children_card b u) hU
          exact (add_le_add (hdSup _ hK x hx) hsum).trans hT
        refine (forest_degree_product_mean_floor H w C' (fun j=>m j.1.val) (d u.1.val.width)
          T hw hw1 hh hsmall).trans_eq ?_
        congr 1
        funext x
        rw [forestOccurrence_children_prod b u (fun c=>1+m c x)]
        unfold forestBranchPsi d phi forestHostField
        rw [add_sub_cancel,forest_child_messages_exact]
        rfl
      linarith only [hps]
    have he := forest_normalizer_degree_child H w (d k) C (fun u=>m u.1.val)
      T Dtilt M v hw hw1 hsize (hdMean k hk) (hdL k hk) hmean
      (fun u hu=>(hm u.1.val u.1.property).2)
    refine he.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg T)) v)
    have hpos : 0≤Dtilt := (Real.sqrt_nonneg _).trans (hdL 0 (Nat.zero_le _))
    apply pow_le_pow_left₀ (by positivity)
    have hCr : (↑(forestOccurrenceChildren b a).card : ℝ) ≤ (b : ℝ) := by exact_mod_cast hC
    exact add_le_add_right (mul_le_mul_of_nonneg_right hCr hM) _
  have hLocal : ∀ z ∈ forestNormFactors H w P phi t,1/2≤z ∧ |z-1|≤q := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := forest_norm_factor_origin H w P phi t z hz
    have hc' := hc.trans ht
    let a : ForestOccurrence b := (⟨c,hc'⟩,0)
    have he := hnorm a c.width (c.width_le_max.trans hc')
    have heq : forestExpect H w (forestBranchPsi H w P phi c) =
      forestExpect H w (fun x=>(1+d c.width x)*∏ u ∈ forestOccurrenceChildren b a,(1+m u.1.val x)) := by
      congr 1
      funext x
      rw [forestOccurrence_children_prod b a (fun c=>1+m c x)]
      unfold forestBranchPsi d phi forestHostField
      rw [add_sub_cancel,forest_child_messages_exact]
      rfl
    rw [heq]
    exact he
  have hRoot : 1/2≤forestHostRootFactor H A D t ∧ |forestHostRootFactor H A D t-1|≤q := by
    cases t with
    | nil =>
      have hr : forestHostRootFactor H A D .nil=1 := by
        unfold forestHostRootFactor
        rw [←forest_stationary_root_compensation H A D (fun x=>forestHostField H A D .nil x *
          (forestScaled H w P phi .nil).2 x) hD.ne' hN.ne' hav (fun x hx=>(hd x hx).ne')]
        simp [forestHostField,ForestShape.width,forestScaled,hN.ne']
      rw [hr,sub_self,abs_zero]
      exact ⟨by norm_num, (add_nonneg ((abs_nonneg _).trans (hdMean 0 (Nat.zero_le _))) (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)))⟩
    | cons c s =>
      have hk : s.width≤b := by have h := (ForestShape.width_le_max (.cons c s)).trans ht; exact (Nat.le_succ _).trans h
      let a : ForestOccurrence b := (⟨.cons c s,ht⟩,0)
      have heq : forestHostRootFactor H A D (.cons c s) =
        forestExpect H w (fun x=>(1+d s.width x)*∏ u ∈ forestOccurrenceChildren b a,(1+m u.1.val x)) := by
        unfold forestHostRootFactor forestExpect
        apply sum_congr rfl
        intro x hx
        dsimp only
        rw [forestOccurrence_children_prod b a (fun c=>1+m c x)]
        change w x*(D/forestHostDegree H A x*(phi (.cons c s) x*(forestScaled H w P phi (.cons c s)).2 x)) =
          w x*((1+d s.width x)*(((ForestShape.cons c s).childList.map (fun c=>1+m c x)).prod))
        rw [←forest_child_messages_exact H w P phi (.cons c s) x]
        unfold phi forestHostField d
        rw [ForestShape.width,pow_succ,add_sub_cancel]
        let z := forestHostDegree H A x
        let u := (forestScaled H w P phi (.cons c s)).2 x
        have hcan : D/z*(z/D)=1 := by field_simp [hD.ne',show z ≠ 0 from (hd x hx).ne']
        change w x*(D/z*((z/D)^s.width*(z/D)*u)) = w x*((z/D)^s.width*u)
        calc
          _ = (D/z*(z/D))*(w x*((z/D)^s.width*u)) := by ring
          _ = _ := by rw [hcan,one_mul]
      rw [heq]
      exact hnorm a s.width hk
  exact forest_host_count_log_error H A D t q q hD hN hA0 hd hav hLocal hRoot

end
end JSP960.CriticalQuery.FixedSample

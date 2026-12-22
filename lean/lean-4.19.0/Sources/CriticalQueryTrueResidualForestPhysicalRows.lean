module

public import CriticalQueryTrueResidualForestPhysicalCount
public import CriticalQueryTrueResidualForestRows
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
noncomputable section
variable {X : Type*} [DecidableEq X] [Fintype X]

omit [DecidableEq X] [Fintype X] in
theorem forest_branch_psi_near_one (H : Finset X) (w : X→ℝ) (P : X→X→ℝ)
    (phi : ForestShape→X→ℝ) (b : ℕ) (a : ForestOccurrence b)
    (η U T : ℝ) (hU : 0≤U) (hT : η+(b:ℝ)*U≤T)
    (hphi : ∀ x ∈ H,|phi a.1.val x-1|≤η)
    (hm : ∀ t,t.maxWidth≤b → ∀ x ∈ H,|forestBranchMessage H w P phi t x|≤U)
    (x : X) (hx : x ∈ H) :
    |forestBranchPsi H w P phi a.1.val x-1|≤T+Real.exp T*T^2 := by
  classical
  let d := phi a.1.val x-1
  let C := forestOccurrenceChildren b a
  let u := fun j : ForestOccurrence b=>forestBranchMessage H w P phi j.1.val x
  let z := |d|+∑ j ∈ C,|u j|
  have hs : (∑ j ∈ C,|u j|)≤(b:ℝ)*U := by
    calc
      _ ≤ ∑ j ∈ C,U := sum_le_sum (fun j hj=>hm j.1.val j.1.property x hx)
      _ = (C.card:ℝ)*U := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast forestOccurrence_children_card b a) hU
  have hz : z≤T := (add_le_add (hphi x hx) hs).trans hT
  have hz0 : 0≤z := add_nonneg (abs_nonneg _) (sum_nonneg (fun _ _=>abs_nonneg _))
  have hpsi : forestBranchPsi H w P phi a.1.val x = (1+d)*∏ j ∈ C,(1+u j) := by
    change _ = (1+d)*∏ j ∈ forestOccurrenceChildren b a,(1+forestBranchMessage H w P phi j.1.val x)
    rw [forestOccurrence_children_prod b a (fun c=>1+forestBranchMessage H w P phi c x)]
    unfold forestBranchPsi d
    rw [add_sub_cancel,forest_child_messages_exact]
  rw [hpsi]
  let L := d+∑ j ∈ C,u j
  let p := (1+d)*(∏ j ∈ C,(1+u j))
  have hl : |L|≤z := (abs_add_le _ _).trans (add_le_add_right (abs_sum_le_sum_abs _ _) _)
  have he : |p-1-L|≤Real.exp T*T^2 := by
    have h0 := forest_degree_product_remainder C u d
    have he : p-1-L=p-1-d-∑ j ∈ C,u j := by unfold L;ring
    rw [he]
    refine h0.trans ?_
    exact mul_le_mul (Real.exp_le_exp.mpr hz)
      (pow_le_pow_left₀ hz0 hz _) (sq_nonneg _) (Real.exp_nonneg _)
  change |p-1|≤_
  calc
    _ = |L+(p-1-L)| := by congr 1; ring
    _ ≤ |L|+|p-1-L| := abs_add_le _ _
    _ ≤ _ := add_le_add (hl.trans hz) he

omit [DecidableEq X] [Fintype X] in
/-- Actual child branch weights, from raw host counts, are a single positive
scalar times the normalized-message weights. -/
theorem forest_host_raw_row_factor (H : Finset X) (A : X→X→ℝ) (D : ℝ) (t : ForestShape)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hA : ∀ x ∈ H,∀ y ∈ H,0≤A x y) (hd : ∀ x ∈ H,0<forestHostDegree H A x)
    (hav : ∑ x ∈ H,forestHostDegree H A x=(H.card:ℝ)*D) :
    let w := forestHostStationary H A
    let P := forestHostTransition H A
    let phi := forestHostField H A D
    ∃ c : ℝ,0<c ∧ ∀ x ∈ H,forestHostHom H A t x=c*forestBranchPsi H w P phi t x := by
  dsimp only
  let w := forestHostStationary H A
  let P := forestHostTransition H A
  let phi := forestHostField H A D
  have hZ : 0<∑ y ∈ H,forestHostDegree H A y := by rw [hav]; positivity
  have hw : ∀ x ∈ H,0≤w x := fun x hx=>div_nonneg (hd x hx).le hZ.le
  have hw1 := forest_host_stationary_sum H A hZ.ne'
  have hP : ∀ x ∈ H,∀ y ∈ H,0≤P x y := fun x hx y hy=>div_nonneg (hA x hx y hy) (hd x hx).le
  have hP1 : ∀ x ∈ H,∑ y ∈ H,P x y=1 := fun x hx=>forest_host_transition_sum H A x (hd x hx).ne'
  have hphi : ∀ s x,x ∈ H → 0<phi s x := fun s x hx=>pow_pos (div_pos (hd x hx) hD) _
  let S := forestScaled H w P phi t
  refine ⟨D^t.mass*S.1,mul_pos (pow_pos hD _) (forest_scaled_pos_on H w P phi hw hw1 hP hP1 hphi t).1,?_⟩
  intro x hx
  rw [forest_host_hom_normalized H A D hD.ne' (fun x hx=>(hd x hx).ne') t x hx]
  change D^t.mass*phi t x*forestRaw H P phi t x = _
  rw [forest_raw_eq_scaled_on H w P phi hw hw1 hP hP1 hphi t x hx]
  change _ = D^t.mass*S.1*(phi t x*S.2 x)
  ring

/-- Conditional row mass for actual raw host maps, including support.
The factor from the number of completions below the chosen type cancels. -/
theorem forest_normalized_row_scale (U : Finset X) (f g : X→ℝ) (c : ℝ)
    (hc : 0<c) (hfg : ∀ x ∈ U,f x=c*g x)
    (hf : ∀ x ∈ U,0≤f x) (hg : ∀ x ∈ U,0≤g x)
    (hfZ : 0<∑ x ∈ U,f x) (hgZ : 0<∑ x ∈ U,g x) (x : X) :
    (normalizedForestRow U f hf hfZ).mass x=(normalizedForestRow U g hg hgZ).mass x := by
  unfold normalizedForestRow
  by_cases hx : x ∈ U
  · simp only [ite_eq_left hx,hfg x hx]
    have he : (∑ x ∈ U,f x)=c*(∑ x ∈ U,g x) := by
      rw [mul_sum]
      exact sum_congr rfl hfg
    rw [he]
    field_simp [hc.ne',hgZ.ne']
  · simp [hx]

end
end JSP960.CriticalQuery.FixedSample

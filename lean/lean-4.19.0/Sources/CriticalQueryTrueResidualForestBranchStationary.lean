module

public import CriticalQueryTrueResidualForestBranchBootstrap
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X I : Type*}

/-- True stationary branch recursion: a small degree tilt generates the
linear source; the scalar normalization defect is charged quadratically. -/
theorem forest_stationary_branch_bootstrap (H : Finset X) (w : X→ℝ) (P : X→X→ℝ)
    (child : I→Finset I) (m d : I→X→ℝ) (height : I→ℕ) (b k : ℕ)
    (B δ L η U T : ℝ) (hB : 0≤B) (hδ : 0≤δ) (hη : 0≤η) (hU : 0≤U)
    (hw : ∀ y ∈ H,0<w y) (hw1 : ∑ y ∈ H,w y=1)
    (hp : ∀ x ∈ H,∑ y ∈ H,P x y = 1)
    (hheight : ∀ v u,u ∈ child v → height u<height v)
    (hb : ∀ v,(child v).card≤b)
    (hd : ∀ v x,x ∈ H → |d v x|≤η)
    (hm : ∀ v x,x ∈ H → m v x=forestMessage H w P
      (fun y=>(1+d v y)*∏ j ∈ child v,(1+m j y)) x)
    (hT : η+(b:ℝ)*U≤T) (hsmall : T+Real.exp T*T^2≤1/2) :
    let Q := fun x y=>P x y-w y
    let J := T+Real.exp T*T^2
    let E := B*η+B*(Real.exp T*T^2)+2*B*J^2
    (∀ x ∈ H,forestRowAbs H Q x≤B) →
    (∀ x ∈ H, ∑ y ∈ H,Q x y^2/w y ≤ L) →
    (∀ f : X→ℝ, (∑ x ∈ H,w x*(forestKernelApply H Q f x)^2) ≤
      δ*(∑ x ∈ H,w x*(f x)^2)) →
    ((∑ j ∈ range (k+1),B^j*((b:ℝ)^j*E)) +
       Real.sqrt L * Real.sqrt (δ^k * ((b:ℝ)^(k+1)*U)^2) ≤ U) →
    ∀ v x,x ∈ H → |m v x|≤U := by
  classical
  dsimp only
  intro hrow hL hL2 hbudget
  let Q := fun x y=>P x y-w y
  let J := T+Real.exp T*T^2
  let E := B*η+B*(Real.exp T*T^2)+2*B*J^2
  let e := fun v x=>m v x-forestKernelApply H Q (fun y=>∑ u ∈ child v,m u y) x
  have hrec : ∀ v x,m v x=e v x+forestKernelApply H Q (fun y=>∑ u ∈ child v,m u y) x := by
    intro v x
    dsimp only [e]
    ring
  have hdefect : ∀ v,(∀ u ∈ child v,∀ y ∈ H,|m u y|≤U) → ∀ y ∈ H,|e v y|≤E := by
    intro v hu x hx
    have hT0 : 0≤T := (add_nonneg hη (mul_nonneg (Nat.cast_nonneg b) hU)).trans hT
    have hsize : ∀ y ∈ H, |d v y|+∑ j ∈ child v,|m j y|≤T := by
      intro y hy
      have hh : (∑ j ∈ child v,|m j y|) ≤ (b:ℝ)*U := by
        calc
          _ ≤ ∑ j ∈ child v,U := sum_le_sum (fun j hj=>hu j hj y hy)
          _ = ((child v).card:ℝ)*U := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb v) hU
      exact (add_le_add (hd v y hy) hh).trans hT
    have hl := forest_message_local_defect H (child v) w P (d v) m T B x hT0 hB
      (fun y hy=>(hw y hy).le) hw1 (hp x hx) (hrow x hx) hsize hsmall
    have hlin : forestKernelApply H Q (fun y=>d v y+∑ j ∈ child v,m j y) x =
        forestKernelApply H Q (d v) x+forestKernelApply H Q (fun y=>∑ j ∈ child v,m j y) x := by
      simp only [forestKernelApply,mul_add,sum_add_distrib]
    let c := forestKernelApply H Q (d v) x
    let a := forestKernelApply H Q (fun y=>∑ j ∈ child v,m j y) x
    change |forestMessage H w P (fun y=>(1+d v y)*∏ j ∈ child v,(1+m j y)) x -
      forestKernelApply H Q (fun y=>d v y+∑ j ∈ child v,m j y) x| ≤ _ at hl
    rw [hlin,←hm v x hx] at hl
    have hc := forest_kernel_apply_abs H Q (d v) B η hη x (hrow x hx) (fun y hy=>hd v y hy)
    change |m v x-a|≤E
    calc
      _ = |c+(m v x-(c+a))| := by congr 1; ring
      _ ≤ |c|+|m v x-(c+a)| := abs_add_le _ _
      _ ≤ _ := (add_le_add hc hl).trans_eq (by unfold E J; ring)
  apply forest_branch_sup_bootstrap H Q w child m e height b k B δ L E U
    hB hδ (by unfold E; positivity) hU hw hw1 hrow hL hL2 hheight hb hrec hdefect hbudget

end
end JSP960.CriticalQuery.FixedSample

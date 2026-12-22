module

public import CriticalQueryTrueResidualForestMessageL2
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X I : Type*}

theorem forest_degree_product_l2 (H : Finset X) (w : X→ℝ) (s : Finset I) (u : I→X→ℝ)
    (d : X→ℝ) (T : ℝ) (hT : 0≤T) (hw : ∀ x ∈ H,0≤w x)
    (hsize : ∀ x ∈ H,|d x|+∑ i ∈ s,|u i x|≤T) :
    forestL2 H w (fun x=>(1+d x)*(∏ i ∈ s,(1+u i x))-1) ≤
      (1+Real.exp T*T)*(forestL2 H w d+∑ i ∈ s,forestL2 H w (u i)) := by
  classical
  let emb : I ↪ Option I := ⟨some,fun _ _ h=>Option.some.inj h⟩
  let v : Option I→X→ℝ := fun o=>o.elim d u
  have hv0 : v none = d := rfl
  have hvs (i : I) : v (emb i) = u i := rfl
  have hn : (none : Option I) ∉ s.map emb := by simp [emb]
  have hs : ∀ x ∈ H,∑ i ∈ insert none (s.map emb),|v i x|≤T := by
    intro x hx
    simpa only [sum_insert hn,sum_map,hv0,hvs] using hsize x hx
  have H := forest_product_l2 H w (insert none (s.map emb)) v T hT hw hs
  simpa only [prod_insert hn,prod_map,sum_insert hn,sum_map,hv0,hvs] using H

theorem forest_degree_product_mean_floor (H : Finset X) (w : X→ℝ) (s : Finset I)
    (u : I→X→ℝ) (d : X→ℝ) (T : ℝ)
    (hw : ∀ x ∈ H,0≤w x) (hw1 : ∑ x ∈ H,w x=1)
    (hsize : ∀ x ∈ H,|d x|+∑ i ∈ s,|u i x|≤T)
    (hsmall : T+Real.exp T*T^2≤1/2) :
    1/2≤forestExpect H w (fun x=>(1+d x)*(∏ i ∈ s,(1+u i x))) := by
  classical
  let p := fun x=>(1+d x)*(∏ i ∈ s,(1+u i x))
  have hf : ∀ x ∈ H,1/2≤p x := by
    intro x hx
    let S := ∑ i ∈ s,|u i x|
    let C := |d x|+S
    have hC : 0≤C := add_nonneg (abs_nonneg _) (sum_nonneg (fun _ _=>abs_nonneg _))
    have hr : |p x-1-d x-∑ i ∈ s,u i x|≤Real.exp T*T^2 := by
      refine (forest_degree_product_remainder s (fun i=>u i x) (d x)).trans ?_
      exact mul_le_mul (Real.exp_le_exp.mpr (hsize x hx)) (pow_le_pow_left₀ hC (hsize x hx) _)
        (sq_nonneg _) (Real.exp_nonneg _)
    have hl : |d x+(∑ i ∈ s,u i x)|≤T :=
      (abs_add_le _ _).trans ((add_le_add (le_refl _) (abs_sum_le_sum_abs _ _)).trans (hsize x hx))
    linarith only [(abs_le.mp hr).1,(abs_le.mp hl).1,hsmall]
  change (1/2:ℝ) ≤ ∑ x ∈ H,w x*p x
  calc
    _ = ∑ x ∈ H,w x*(1/2:ℝ) := by rw [←sum_mul,hw1,one_mul]
    _ ≤ _ := sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_left (hf x hx) (hw x hx))

/-- After the sup bootstrap, the local L² norm is controlled by the true
degree variance rather than the worst vertex degree error. -/
theorem forest_stationary_branch_l2 (H : Finset X) (w : X→ℝ) (P : X→X→ℝ)
    (child : I→Finset I) (m d : I→X→ℝ) (height : I→ℕ) (b : ℕ)
    (δ D U T M : ℝ) (hδ : 0≤δ) (hU : 0≤U) (hM : 0≤M)
    (hw : ∀ y ∈ H,0≤w y) (hw1 : ∑ y ∈ H,w y=1)
    (hp : ∀ x ∈ H,∑ y ∈ H,P x y=1)
    (hheight : ∀ v u,u ∈ child v → height u<height v)
    (hb : ∀ v,(child v).card≤b)
    (hd : ∀ v, forestL2 H w (d v) ≤ D)
    (hSup : ∀ v x,x ∈ H → |d v x|+(b:ℝ)*U≤T)
    (hUbound : ∀ v x,x ∈ H → |m v x|≤U)
    (hm : ∀ v x,x ∈ H → m v x=forestMessage H w P
      (fun y=>(1+d v y)*∏ j ∈ child v,(1+m j y)) x)
    (hsmall : T+Real.exp T*T^2≤1/2)
    (hL : ∀ f : X→ℝ, forestL2 H w (forestKernelApply H (fun x y=>P x y-w y) f) ≤
      δ*forestL2 H w f)
    (hbudget : 2*δ*((1+Real.exp T*T)*(D+(b:ℝ)*M)) ≤ M) :
    ∀ v,forestL2 H w (m v) ≤ M := by
  suffices Hg : ∀ n : ℕ,∀ v, height v=n → forestL2 H w (m v)≤M by exact fun v=>Hg (height v) v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv
    let p := fun x=>(1+d v x)*(∏ i ∈ child v,(1+m i x))
    by_cases hH : H.Nonempty
    · obtain ⟨x,hx⟩ := hH
      have hT : 0≤T := (add_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg b) hU)).trans (hSup v x hx)
      have ht : ∀ x ∈ H,|d v x|+∑ i ∈ child v,|m i x|≤T := by
        intro y hy
        have hsum : (∑ i ∈ child v,|m i y|)≤(b:ℝ)*U := by
          calc
            _ ≤ ∑ i ∈ child v,U := sum_le_sum (fun i hi=>hUbound i y hy)
            _ = ((child v).card:ℝ)*U := by simp
            _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb v) hU
        exact (add_le_add (le_refl _) hsum).trans (hSup v y hy)
      have hz := forest_degree_product_mean_floor H w (child v) m (d v) T hw hw1 ht hsmall
      have hl := forest_degree_product_l2 H w (child v) m (d v) T hT hw ht
      have hs : (∑ i ∈ child v,forestL2 H w (m i))≤(b:ℝ)*M := by
        calc
          _ ≤ ∑ i ∈ child v,M := sum_le_sum (fun i hi=>ih (height i) ((hheight v i hi).trans_eq hv) i rfl)
          _ = ((child v).card:ℝ)*M := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb v) hM
      rw [forest_l2_congr_host H w _ (forestMessage H w P p) (hm v)]
      refine (forest_message_l2 H w P p δ hw1 hp hz hL).trans ?_
      refine (mul_le_mul_of_nonneg_left (hl.trans ?_) (by positivity : 0≤2*δ)).trans hbudget
      exact mul_le_mul_of_nonneg_left (add_le_add (hd v) hs) (by positivity)
    · have he := not_nonempty_iff_eq_empty.mp hH
      simpa only [he,forestL2,forestExpect,sum_empty,Real.sqrt_zero] using hM

end
end JSP960.CriticalQuery.FixedSample

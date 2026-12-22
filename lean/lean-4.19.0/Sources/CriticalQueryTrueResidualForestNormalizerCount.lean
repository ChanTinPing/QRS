module

public import CriticalQueryTrueResidualForestDegreePower
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X I : Type*}

/-- One true normalizer under stationary centering. The child mean terms
drop out exactly; the remaining degree-power bias is paid separately. -/
theorem forest_normalizer_degree_child (H : Finset X) (w d : X→ℝ) (s : Finset I)
    (m : I→X→ℝ) (T D M v : ℝ)
    (hw : ∀ x ∈ H,0≤w x) (hw1 : ∑ x ∈ H,w x=1)
    (hs : ∀ x ∈ H,|d x|+∑ i ∈ s,|m i x|≤T)
    (hdegree : |forestExpect H w d|≤v) (hD : forestL2 H w d≤D)
    (hmean : ∀ i ∈ s,forestExpect H w (m i)=0)
    (hnorm : ∀ i ∈ s,forestL2 H w (m i)≤M) :
    |forestExpect H w (fun x=>(1+d x)*∏ i ∈ s,(1+m i x))-1| ≤
      v+Real.exp T*(D+(s.card:ℝ)*M)^2 := by
  classical
  let emb : I ↪ Option I := ⟨some,fun _ _ h=>Option.some.inj h⟩
  let u : Option I→X→ℝ := fun o=>o.elim d m
  have hn : (none : Option I) ∉ s.map emb := by simp [emb]
  have hs' : ∀ x ∈ H,∑ i ∈ insert none (s.map emb),|u i x|≤T := by
    intro x hx
    rw [sum_insert hn,sum_map]
    exact hs x hx
  have hlinear : |∑ i ∈ insert none (s.map emb),forestExpect H w (u i)|≤v := by
    rw [sum_insert hn,sum_map]
    change |forestExpect H w d+∑ i ∈ s,forestExpect H w (m i)|≤v
    rw [sum_eq_zero hmean,add_zero]
    exact hdegree
  have hh := forest_normalizer_budget H w (insert none (s.map emb)) u v T hw hw1 hs' hlinear
  simp only [prod_insert hn,prod_map,sum_insert hn,sum_map] at hh
  change |forestExpect H w (fun x=>(1+d x)*∏ i ∈ s,(1+m i x))-1| ≤
    v+Real.exp T*(forestL2 H w d+∑ i ∈ s,forestL2 H w (m i))^2 at hh
  refine hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg T)) v)
  apply pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (sum_nonneg (fun _ _=>Real.sqrt_nonneg _)))
  apply add_le_add hD
  change (∑ i ∈ s, forestL2 H w (m i)) ≤ (s.card:ℝ)*M
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hnorm

theorem forest_log_near_one (x : ℝ) (hx : 1/2≤x) : |Real.log x|≤2*|x-1| := by
  have hx0 : 0<x := by linarith
  apply abs_le.mpr
  have hu := Real.log_le_sub_one_of_pos hx0
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
  rw [Real.log_inv] at hl
  constructor
  · have hg : x⁻¹-1 ≤ 2*|x-1| := by
      have hn : (1-x) ≤ |x-1| := by
        have H := neg_abs_le (x-1)
        linarith only [H]
      have h1 : x⁻¹-1 = (1-x)/x := by field_simp [hx0.ne']
      rw [h1]
      refine (div_le_iff₀ hx0).2 (hn.trans ?_)
      nlinarith only [mul_le_mul_of_nonneg_left hx (abs_nonneg (x-1))]
    linarith only [hl,hg]
  · have hg : x-1≤|x-1| := le_abs_self _
    linarith only [hu,hg,abs_nonneg (x-1)]

theorem forest_list_log_budget (l : List ℝ) (q : ℝ)
    (hl : ∀ x ∈ l,1/2≤x ∧ |x-1|≤q) :
    |Real.log l.prod|≤(l.length:ℝ)*(2*q) := by
  have hpos : ∀ t : List ℝ, (∀ x ∈ t, 1/2≤x) → 0<t.prod := by
    intro t
    induction t with
    | nil => simp
    | cons a t ht =>
      intro hs
      rw [List.prod_cons]
      exact mul_pos (by have he := hs a (by simp); linarith)
        (ht (fun x hx=>hs x (List.mem_cons_of_mem _ hx)))
  induction l with
  | nil => simp
  | cons x l ih =>
    have htail : ∀ y ∈ l,1/2≤y ∧ |y-1|≤q := fun y hy=>hl y (List.mem_cons_of_mem _ hy)
    have hx := hl x (by simp)
    have hxp : 0<x := by linarith only [hx.1]
    have hlp : 0<l.prod := hpos l (fun y hy=>(htail y hy).1)
    rw [List.prod_cons,Real.log_mul hxp.ne' hlp.ne']
    calc
      _ ≤ |Real.log x|+|Real.log l.prod| := abs_add_le _ _
      _ ≤ 2*q+(l.length:ℝ)*(2*q) := add_le_add
        ((forest_log_near_one x hx.1).trans (mul_le_mul_of_nonneg_left hx.2 (by norm_num)))
        (ih htail)
      _ = _ := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; ring

end
end JSP960.CriticalQuery.FixedSample

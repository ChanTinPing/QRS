module

public import Response.QRS.Gram.Binary
@[expose] public section

/-!
# Two-state callers without a chart, an eigenvalue test or an anchor hypothesis
-/
noncomputable section
namespace Response.QRS.Gram.Binary
open Matrix Real Finset
variable {M B : Mat} {u v : Vec} {X ι : Type} [Fintype ι]

theorem diag_nn (hu : ∀ j, 0 ≤ u j) : 0 ≤ form compat u u := by
  simp [form,compat,mulVec,dotProduct,Fin.sum_univ_two]
  have := hu 0
  have := hu 1
  positivity

theorem diag_pos (hu : ∀ j, 0 ≤ u j) (hf : 0 < u 1) : 0 < form compat u u := by
  simp [form,compat,mulVec,dotProduct,Fin.sum_univ_two]
  have := hu 0
  positivity

theorem apply_nn (hm : ∀ i j, 0 ≤ M i j) (hu : ∀ j, 0 ≤ u j) (i : Fin 2) :
    0 ≤ (M *ᵥ u) i := by
  unfold mulVec dotProduct
  exact sum_nonneg fun j _ => mul_nonneg (hm i j) (hu j)

theorem free_out {r : ℝ} (hm : ∀ i j, 0 ≤ M i j)
    (pull : Mᵀ * compat * M = r • B) (hr : 0 < r) (loss : (B-compat).PosSemidef)
    (hu : ∀ j, 0 ≤ u j) (hf : 0 < u 1) : 0 < (M *ᵥ u) 1 := by
  have hl := loss.dotProduct_mulVec_nonneg u
  rw [star_trivial,sub_mulVec,dotProduct_sub] at hl
  have hh : 0 < form B u u := (diag_pos hu hf).trans_le (sub_nonneg.mp hl)
  have ho := mul_pos hr hh
  rw [←pull_form pull] at ho
  by_contra! hn
  have he := le_antisymm hn (apply_nn hm hu 1)
  generalize M *ᵥ u = w at he ho
  simp [form,compat,mulVec,dotProduct,Fin.sum_univ_two,he] at ho

theorem Test.raw (h : Test M) (hm : ∀ i j, 0 ≤ M i j)
    (z : ι → Vec) (hz : ∀ i j, 0 ≤ z i j) (hf : ∀ i, 0 < z i 1)
    {w : ι → ℝ} (hw : ∑ i, w i = 0) :
    energy (logCost (form compat)) w (fun i => M *ᵥ z i) ≤
      energy (logCost (form compat)) w z := by
  obtain ⟨r,hr,B,pull,out,loss⟩ := h
  refine raw_response pull hr e out loss z ?_ (fun i => diag_pos (hz i) (hf i)) hw
  intro i
  have he : ∀ j, 0 ≤ e j := by intro j;fin_cases j <;> norm_num [e]
  have hx := free_out hm pull hr loss (hz i) (hf i)
  have hy := free_out hm pull hr loss he (by norm_num [e])
  suffices 0 < r * form B (z i) e from pos_of_mul_pos_right this hr.le
  rw [←pull_form pull]
  have hu := apply_nn hm (hz i) 0
  have hv := apply_nn hm he 0
  generalize M *ᵥ z i = a at hx hu ⊢
  generalize M *ᵥ e = b at hy hv ⊢
  simp [form,compat,mulVec,dotProduct,Fin.sum_univ_two]
  positivity

theorem Test.selected (h : Test M) (hm : ∀ i j, 0 ≤ M i j)
    (g : ι → X) (z : ι → Vec) (x : X → Vec) (w : ι → ℝ)
    (hz : ∀ i j, 0 ≤ z i j) (hx : ∀ y j, 0 ≤ x y j) (hf : ∀ y, 0 < x y 1)
    (hw : ∀ j, ∀ F : X → ℝ, ∑ i, w i * z i j * F (g i) = 0) :
    let E := energy (likelihoodCost compat g (update M ∘ z) (update M ∘ x))
      (fun i => w i * (retained M (z i) / retained M (x (g i)))) id
    0 ≤ E ∧ E ≤ energy (likelihoodCost compat g z x) w id := by
  obtain ⟨r,hr,B,pull,out,loss⟩ := h
  exact response_energy pull hr hm e out loss g z x w hz hx hw
    (fun i => diag_nn (hz i)) (fun j => diag_pos (hx j) (hf j))

end Response.QRS.Gram.Binary
#print axioms Response.QRS.Gram.Binary.Test.raw
#print axioms Response.QRS.Gram.Binary.Test.selected

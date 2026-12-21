module

public import Response.Regular.StarDist
@[expose] public section

open Finset Real Equiv
open scoped Classical
noncomputable section
namespace Response.Regular.Twin

variable {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

def menu (x : StarWord C d) := univ.filter fun i => ∀ j, x j ≠ some i

def share (i : C) (x : StarWord C d) : ℝ :=
  (if i ∈ menu x then 1 else 0)/(menu x).card

theorem menu_size (x : StarWord C d) : (menu x).card = (absent (hardSet C) x).card := by
  have e : (menu x).image some = absent (hardSet C) x := by
    ext a
    cases a <;> simp [menu,absent,hardSet]
  rw [← e,card_image_of_injective _ (Option.some_injective C)]

theorem share_total (p : ℝ) (x : StarWord C d) :
    (∑ i, starLaw p x * share i x) = starLaw p x := by
  by_cases h : 1 ≤ (menu x).card
  · have ne : ((menu x).card:ℝ) ≠ 0 := by positivity
    rw [← mul_sum]
    simp only [share,← sum_div,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul,mul_one,div_self ne]
  · rw [menu_size] at h
    simp [starLaw,h]

def rename (e : Perm C) : Perm (StarWord C d) where
  toFun x j := (optionCongr e) (x j)
  invFun x j := (optionCongr e).symm (x j)
  left_inv x := by funext j; exact (optionCongr e).symm_apply_apply _
  right_inv x := by funext j; simp

theorem mem_rename (x : StarWord C d) (e : Perm C) (i : C) :
    e i ∈ menu (rename e x) ↔ i ∈ menu x := by
  have t (j) : rename e x j = some (e i) ↔ x j = some i :=
    show optionCongr e (x j) = optionCongr e (some i) ↔ _ from (optionCongr e).injective.eq_iff
  simp only [menu,mem_filter,mem_univ,true_and,ne_eq,t]

theorem size_rename (x : StarWord C d) (e : Perm C) :
    (menu (rename e x)).card = (menu x).card := by
  have t : menu (rename e x) = (menu x).image e := by
    ext a
    obtain ⟨i,rfl⟩ := e.surjective a
    simp [mem_rename]
  rw [t,card_image_of_injective _ e.injective]

theorem law_rename (p : ℝ) (x : StarWord C d) (e : Perm C) :
    starLaw p (rename e x) = starLaw p x := by
  have t (j) : plantedLetter C p (rename e x j) = plantedLetter C p (x j) := by
    change plantedLetter C p (optionCongr e (x j)) = _
    cases x j <;> rfl
  simp only [starLaw,← menu_size,size_rename,wordMass,t]

theorem share_uniform {p : ℝ} (hz : 0 < Z p (Fintype.card C) d) (i : C) :
    (Fintype.card C:ℝ) * (∑ x : StarWord C d, starLaw p x * share i x) = 1 := by
  have same (j : C) : (∑ x : StarWord C d, starLaw p x * share j x) =
      ∑ x : StarWord C d, starLaw p x * share i x := by
    let e := swap i j
    rw [← Equiv.sum_comp (rename e) (fun x : StarWord C d => starLaw p x * share j x)]
    have t (x : StarWord C d) : j ∈ menu (rename e x) ↔ i ∈ menu x := by
      simpa only [e,swap_apply_left] using mem_rename x e i
    simp only [law_rename,share,t,size_rename]
  have s : (∑ j, ∑ x : StarWord C d, starLaw p x * share j x) = 1 := by
    rw [sum_comm]
    simp only [share_total,star_total hz]
  simpa only [same,sum_const,card_univ,nsmul_eq_mul] using s

end Response.Regular.Twin

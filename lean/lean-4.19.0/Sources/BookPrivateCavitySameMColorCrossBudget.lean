module

public import BookPrivateCavitySameMColorCross
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]

def componentSize (comp : V→I) (i : I) : ℝ :=
  ((Finset.univ.filter (fun x => comp x=i)).card : ℝ)

noncomputable def componentSquareMass (comp : V→I) : ℝ := ∑ i,(componentSize comp i)^2

omit [Fintype I] in
theorem crossCoeff_le_sizes [DecidableEq V] (comp : V→I) (W : V×V→ℝ) (M : ℝ)
    (hM : 0≤M) (hW : ∀ xy,|W xy|≤M) (i j : I) :
    |crossCoeff comp W {i,j}|≤2*M*componentSize comp i*componentSize comp j := by
  let S : Finset (V×V) := (crossTerms comp).filter (fun xy => crossComponent comp xy={i,j})
  let Ci : Finset V := Finset.univ.filter (fun x => comp x=i)
  let Cj : Finset V := Finset.univ.filter (fun x => comp x=j)
  have hsub : S ⊆ (Ci ×ˢ Cj) ∪ (Cj ×ˢ Ci) := by
    intro xy hxy
    have hkey := (Finset.mem_filter.mp hxy).2
    have hx : comp xy.1=i ∨ comp xy.1=j := by
      have hx : comp xy.1∈crossComponent comp xy := by simp [crossComponent]
      rw [hkey] at hx
      simpa using hx
    have hy : comp xy.2=i ∨ comp xy.2=j := by
      have hy : comp xy.2∈crossComponent comp xy := by simp [crossComponent]
      rw [hkey] at hy
      simpa using hy
    have hd : comp xy.1≠comp xy.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hxy).1).2
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact (hd (hx.trans hy.symm)).elim
    · simp [Ci,Cj,hx,hy]
    · simp [Ci,Cj,hx,hy]
    · exact (hd (hx.trans hy.symm)).elim
  have hc : S.card ≤ Ci.card*Cj.card+Cj.card*Ci.card := by
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simpa only [Finset.card_product] using h
  change |∑ xy∈S,W xy|≤2*M*(Ci.card:ℝ)*(Cj.card:ℝ)
  calc
    _ ≤ ∑ xy∈S,|W xy| := Finset.abs_sum_le_sum_abs W S
    _ ≤ ∑ _∈S,M := Finset.sum_le_sum fun x _ => hW x
    _ ≤ _ := by
      have hc' : (S.card:ℝ) ≤ (Ci.card:ℝ)*(Cj.card:ℝ)+(Cj.card:ℝ)*(Ci.card:ℝ) := by exact_mod_cast hc
      simp only [Finset.sum_const,nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hc' hM]

theorem finset_sum_image_le_of_nonneg {A B : Type*} [DecidableEq B]
    (s : Finset A) (f : A→B) (w : B→ℝ) (h : ∀ x,0≤w x) :
    (∑ b∈s.image f,w b)≤∑ a∈s,w (f a) := by
  rw [←Finset.sum_fiberwise_of_maps_to (g:=f) (fun a ha => Finset.mem_image_of_mem f ha)]
  refine Finset.sum_le_sum fun b hb => ?_
  obtain ⟨a,ha,hfa⟩ := Finset.mem_image.mp hb
  have hm : a∈s.filter (fun x => f x=b) := Finset.mem_filter.mpr ⟨ha,hfa⟩
  have hh := Finset.single_le_sum (s:=s.filter (fun x => f x=b)) (f:=fun a => w (f a))
    (fun a _ => h (f a)) hm
  simpa [hfa] using hh

theorem crossCoeff_sq_sum_le [DecidableEq V] (comp : V→I) (W : V×V→ℝ) (M : ℝ)
    (hM : 0≤M) (hW : ∀ xy,|W xy|≤M) :
    (∑ S∈crossRoster comp,(crossCoeff comp W S)^2) ≤ 4*M^2*(componentSquareMass comp)^2 := by
  let L : Finset (I×I) := Finset.univ.filter (fun ij => ij.1≠ij.2)
  let f : I×I→Finset I := fun ij => {ij.1,ij.2}
  have hr : crossRoster comp ⊆ L.image f := by
    intro S hS
    obtain ⟨xy,hxy,rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_image.mpr ⟨(comp xy.1,comp xy.2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hxy).2⟩,rfl⟩
  calc
    _ ≤ ∑ S∈L.image f,(crossCoeff comp W S)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hr (by intros; positivity)
    _ ≤ ∑ ij∈L,(crossCoeff comp W (f ij))^2 :=
      finset_sum_image_le_of_nonneg L f _ (fun _ => sq_nonneg _)
    _ ≤ ∑ ij∈L, 4*M^2*(componentSize comp ij.1)^2*(componentSize comp ij.2)^2 := by
      refine Finset.sum_le_sum fun ij _ => ?_
      have h := crossCoeff_le_sizes comp W M hM hW ij.1 ij.2
      change |crossCoeff comp W (f ij)|≤_ at h
      rw [←sq_abs (crossCoeff comp W (f ij))]
      have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
      convert hs using 1
      ring
    _ ≤ ∑ ij : I×I, 4*M^2*(componentSize comp ij.1)^2*(componentSize comp ij.2)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (f:=fun ij : I×I =>
        4*M^2*(componentSize comp ij.1)^2*(componentSize comp ij.2)^2)
        (Finset.subset_univ L) (fun _ _ _ => by positivity)
    _ = _ := by
      unfold componentSquareMass
      rw [←Finset.univ_product_univ,Finset.sum_product]
      simp_rw [mul_assoc,←Finset.mul_sum,←Finset.sum_mul,pow_two]

end JSP960.BookPrivateCavity.SameM

module

public import ZigzagLowSingleExponent
@[expose] public section

/-! A label field supported on a residue has its exact fair intensity
and its exact through-edge intensity in the ambient graph. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

def residueTagProb {n b : ℕ} (V : Block n) (z : ℝ) (s : Label n b) : ℝ := if s.val ⊆ V then z else 0

private theorem residueLabel_image {n b : ℕ} (V : Block n) (p : Block n → Prop) [DecidablePred p] :
    ((univ : Finset (Label n b)).filter (fun U => U.val ⊆ V ∧ p U.val)).image Subtype.val =
      (V.powersetCard b).filter p := by
  ext U
  rw [mem_image,mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨sub,pr⟩ := (mem_filter.mp hs).2
    exact ⟨⟨sub,(mem_powersetCard.mp s.property).2⟩,pr⟩
  · rintro ⟨⟨sub,card⟩,pr⟩
    exact ⟨⟨U,mem_powersetCard.mpr ⟨subset_univ _,card⟩⟩,mem_filter.mpr ⟨mem_univ _,sub,pr⟩,rfl⟩

theorem fairIntensity_residue {n b : ℕ} (V : Block n) (z : ℝ) :
    fairIntensity (b:=b) (residueTagProb V z) = z*expected V.card b := by
  unfold fairIntensity fairTagged residueTagProb expected
  simp_rw [ite_div,zero_div,← sum_filter]
  rw [sum_const,nsmul_eq_mul]
  have e := residueLabel_image (b:=b) V (fun _ => True)
  simp only [and_true,filter_true] at e
  have ef := congrArg Finset.card e
  rw [card_image_of_injective _ Subtype.val_injective,card_powersetCard] at ef
  rw [ef]
  ring

theorem fairEdgeIntensity_residue {n b : ℕ} (V : Block n) (z : ℝ) (e : Fin n × Fin n) (hb : 2 ≤ b) :
    fairEdgeIntensity (b:=b) (residueTagProb V z) e =
      if e ∈ inside V then z*((V.card-2).choose (b-2):ℝ)/(2:ℝ)^(b.choose 2) else 0 := by
  unfold fairEdgeIntensity fairTagged residueTagProb
  simp_rw [ite_div,zero_div,← sum_filter]
  rw [sum_const,nsmul_eq_mul,filter_filter]
  have h : ((univ : Finset (Label n b)).filter (fun U => e ∈ inside U.val ∧ U.val ⊆ V)).image Subtype.val =
      (V.powersetCard b).filter (fun U => e ∈ inside U) := by
    refine Eq.trans ?_ (residueLabel_image (b:=b) V (fun U => e ∈ inside U))
    congr 1
    ext U
    simp [and_comm]
  have count := congrArg Finset.card h
  rw [card_image_of_injective _ Subtype.val_injective] at count
  rw [count]
  by_cases he : e ∈ inside V
  · rw [ite_eq_left he]
    have a := (mem_filter.mp he).2
    have card : ({e.1,e.2} : Block n).card = 2 := card_pair (ne_of_lt a)
    have s : ({e.1,e.2} : Block n) ⊆ V := by
      have q := mem_product.mp (mem_filter.mp he).1
      exact insert_subset_iff.mpr ⟨q.1,singleton_subset_iff.mpr q.2⟩
    have eq : ((V.powersetCard b).filter (fun U => e ∈ inside U)) =
        (V.powersetCard b).filter (fun U => ({e.1,e.2} : Block n) ⊆ U) := by
      ext U
      simp only [mem_filter,inside,mem_product,insert_subset_iff,singleton_subset_iff,a,and_true]
    have e' : ((V.powersetCard b).filter (fun U => ({e.1,e.2} : Block n) ⊆ U)).card =
        (V.card-2).choose (b-2) := by
      have u := containing_card s (show ({e.1,e.2} : Block n).card ≤ b by rwa [card])
      rw [card] at u
      convert u using 1
      congr 1
      ext U
      simp only [mem_filter]
    rw [eq,e']
    ring
  · rw [ite_eq_right he]
    have eq : (V.powersetCard b).filter (fun U => e ∈ inside U) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro U hu
      obtain ⟨hU,he'⟩ := mem_filter.mp hu
      have sub := (mem_powersetCard.mp hU).1
      obtain ⟨ab,lt⟩ := mem_filter.mp he'
      obtain ⟨a,b⟩ := mem_product.mp ab
      exact he (mem_filter.mpr ⟨mem_product.mpr ⟨sub a,sub b⟩,lt⟩)
    rw [eq,card_empty,Nat.cast_zero,zero_mul]

theorem residueTagProb_union {n b : ℕ} (V V' : Block n) (z : ℝ) (s : Label n b) :
    residueTagProb V z s+residueTagProb V' z s-residueTagProb V z s*residueTagProb V' z s =
      residueTagProb V z s+residueTagProb V' z s-residueTagProb (V ∩ V') (z^2) s := by
  unfold residueTagProb
  by_cases h : s.val ⊆ V <;> by_cases h' : s.val ⊆ V'
  · rw [ite_eq_left h,ite_eq_left h',ite_eq_left (subset_inter h h'),pow_two]
  · rw [ite_eq_left h,ite_eq_right h',ite_eq_right (fun e => h' (e.trans inter_subset_right)),mul_zero]
  · rw [ite_eq_right h,ite_eq_left h',ite_eq_right (fun e => h (e.trans inter_subset_left)),zero_mul]
  · rw [ite_eq_right h,ite_eq_right h',ite_eq_right (fun e => h (e.trans inter_subset_left)),zero_mul]

end Response.Zigzag.Replica.FibreRepair

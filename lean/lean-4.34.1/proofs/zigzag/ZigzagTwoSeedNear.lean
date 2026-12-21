module

public import ZigzagTwoSeedGeometry
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section

/-! Finite counting in the near two-seed range. The asymmetric slice
records the outside count and the count on the less-used exclusive side. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

variable {n b : ℕ}

def nearSeedSlice (s t : Label n b) (r l : ℕ) : Finset (Label n b) :=
  univ.filter (fun u => (seedOutside s t u).card = r ∧ (seedRight s t u).card = l)

theorem nearSeedSlice_card (s t : Label n b) (r l : ℕ) :
    (nearSeedSlice s t r l).card ≤ b^(r+2*l)*n^r := by
  let V := s.val ∪ t.val
  let C := t.val \ s.val
  let T := (s.val.powersetCard (r+l)) ×ˢ (C.powersetCard l ×ˢ ((Vᶜ : Block n).powersetCard r))
  have room : C.card ≤ b := (card_le_card sdiff_subset).trans_eq (mem_powersetCard.mp t.property).2
  have room' : (Vᶜ : Block n).card ≤ n := by simpa only [Fintype.card_fin] using card_le_univ (Vᶜ : Block n)
  have bound : T.card ≤ b^(r+2*l)*n^r := by
    simp only [T,card_product,card_powersetCard,(mem_powersetCard.mp s.property).2]
    have a₁ := Nat.choose_le_pow b (r+l)
    have a₂ := (Nat.choose_le_pow C.card l).trans (Nat.pow_le_pow_left room l)
    have a₃ := (Nat.choose_le_pow (Vᶜ : Block n).card r).trans (Nat.pow_le_pow_left room' r)
    refine (Nat.mul_le_mul a₁ (Nat.mul_le_mul a₂ a₃)).trans_eq ?_
    rw [← mul_assoc,← pow_add,show r+l+l = r+2*l by omega]
  refine (card_le_card_of_injOn (s:=nearSeedSlice s t r l) (t:=T)
    (fun u => (s.val \ u.val,seedRight s t u,seedOutside s t u)) ?_ ?_).trans bound
  · intro u hu
    obtain ⟨hr,hl⟩ := (mem_filter.mp hu).2
    have e : u.val \ s.val = seedRight s t u ∪ seedOutside s t u := by
      ext x
      simp only [seedOutside,seedRight,mem_sdiff,mem_union,mem_inter]
      tauto
    have d : Disjoint (seedRight s t u) (seedOutside s t u) := disjoint_left.mpr fun x h h' =>
      (mem_sdiff.mp h').2 (mem_union_right _ (mem_sdiff.mp (mem_inter.mp h).2).1)
    have h₁ := card_sdiff_add_card_inter s.val u.val
    have h₂ := card_sdiff_add_card_inter u.val s.val
    rw [inter_comm u.val s.val, e,card_union_of_disjoint d,hr,hl] at h₂
    rw [(mem_powersetCard.mp s.property).2] at h₁
    rw [(mem_powersetCard.mp u.property).2] at h₂
    apply mem_product.mpr
    refine ⟨mem_powersetCard.mpr ⟨sdiff_subset,by change (s.val \ u.val).card = r+l; omega⟩,mem_product.mpr ⟨
      mem_powersetCard.mpr ⟨inter_subset_right,hl⟩, mem_powersetCard.mpr ⟨?_,hr⟩⟩⟩
    exact fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  · intro u hu v hv eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨h₁,h₂,h₃⟩ := eq
    apply Subtype.ext
    ext x
    have e₁ := Finset.ext_iff.mp h₁ x
    have e₂ := Finset.ext_iff.mp h₂ x
    have e₃ := Finset.ext_iff.mp h₃ x
    simp only [seedRight,seedOutside,mem_sdiff,mem_inter,mem_union] at e₁ e₂ e₃
    by_cases inS : x ∈ s.val
    · simpa only [inS,true_and,not_iff_not] using e₁
    · by_cases inT : x ∈ t.val
      · simpa [inS,inT] using e₂
      · simpa [inS,inT] using e₃

def tiltedThird (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ) (s t u : Label n b) : ℝ :=
  taggedMarginal (R ∪ (inside s.val ∪ inside t.val)) θ z u

theorem tiltedThird_le_near (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) {zmax η : ℝ} (zbound : ∀ s, z s ≤ zmax) (hη : 0 ≤ η)
    (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η) {s t u : Label n b} (hu : retained R u)
    (orient : (seedRight s t u).card ≤ (seedLeft s t u).card) :
    tiltedThird R θ z s t u ≤
      2*exp (η*b.choose 2)*zmax /
        (2:ℝ)^(b.choose 2-(b-(seedOutside s t u).card).choose 2+(seedRight s t u).card^2) := by
  let F := R ∪ (inside s.val ∪ inside t.val)
  let S := inside u.val
  let d := b.choose 2-(b-(seedOutside s t u).card).choose 2+(seedRight s t u).card^2
  have card : S.card = b.choose 2 := by rw [inside_size,(mem_powersetCard.mp u.property).2]
  have cost : d ≤ (S \ F).card+1 := by
    have cost₀ := thirdPairs_retained_lower R (s:=s) (t:=t) hu
    have cost₁ : (thirdPairs s t u \ R) = S \ F := by
      ext e
      simp only [thirdPairs,S,F,mem_sdiff,mem_union]
      tauto
    rw [cost₁] at cost₀
    simpa only [d,pow_two] using (Nat.add_le_add_left (Nat.mul_le_mul_right _ orient) _).trans cost₀
  have cap := tiltedAbsence_le_free F S θ hη (inside_subset _)
    (fun e he => field e (inside_subset _ he))
  have cap' : tiltedAbsence F S θ ≤ 2*exp (η*b.choose 2)/(2:ℝ)^d := by
    have big : (2:ℝ)^d ≤ 2*(2:ℝ)^(S \ F).card := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) cost
    calc
      _ ≤ exp (η*S.card)/(2:ℝ)^(S \ F).card := cap
      _ ≤ _ := by
        rw [card]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        rw [show (2:ℝ)*exp (η*b.choose 2)*(2:ℝ)^(S \ F).card =
          exp (η*b.choose 2)*(2*(2:ℝ)^(S \ F).card) by ring]
        exact mul_le_mul_of_nonneg_left big (exp_pos _).le
  unfold tiltedThird taggedMarginal
  refine (mul_le_mul_of_nonneg_left cap' (nn u)).trans ?_
  exact (mul_le_mul_of_nonneg_right (zbound u) (by positivity)).trans_eq (by ring)

end Response.Zigzag.Replica.FibreRepair

module

public import ZigzagActualTagLaw
public import ZigzagTagConditioning
@[expose] public section

/-! The avoidance probability in the actual edge-and-tag cube equals
the normalized marked graph weight. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X I : Type} [DecidableEq X]

private def monomialIndicator (P : Prop) : ℝ := if P then 1 else 0

private theorem monomialIndicator_congr {P Q : Prop} (h : P ↔ Q) : monomialIndicator P = monomialIndicator Q := by
  rw [propext h]

theorem oddsProbability_avoid_expand (B : Finset X) (odds : X → ℝ) (support : I → Finset X) (T : Finset I) :
    oddsProbability B odds (cubeAvoid support T) =
      ∑ A ∈ T.powerset, (-1:ℝ)^A.card * oddsProbability B odds (fun S => A.biUnion support ⊆ S) := by
  have support_eq (S : Finset X) (A : Finset I) : A.biUnion support ⊆ S ↔ ∀ i ∈ A, support i ⊆ S := by
    constructor
    · exact fun h i hi x hx => h (mem_biUnion.mpr ⟨i,hi,hx⟩)
    · intro h e he
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
      exact h i hi he
  have prod_ind (S : Finset X) (A : Finset I) :
      (∏ i ∈ A, monomialIndicator (support i ⊆ S)) = monomialIndicator (A.biUnion support ⊆ S) := by
    rw [monomialIndicator_congr (support_eq S A)]
    by_cases h : ∀ i ∈ A, support i ⊆ S
    · rw [show monomialIndicator (∀ i ∈ A, support i ⊆ S) = 1 from ite_eq_left h]
      exact prod_eq_one fun i hi => ite_eq_left (h i hi)
    · rw [show monomialIndicator (∀ i ∈ A, support i ⊆ S) = 0 from ite_eq_right h]
      push Not at h
      obtain ⟨i,hi,h⟩ := h
      exact prod_eq_zero hi (ite_eq_right h)
  have indicator (S : Finset X) : monomialIndicator (cubeAvoid support T S) =
      ∏ i ∈ T, (1+(-1:ℝ)*monomialIndicator (support i ⊆ S)) := by
    by_cases h : cubeAvoid support T S
    · rw [show monomialIndicator (cubeAvoid support T S) = 1 from ite_eq_left h]
      symm
      exact prod_eq_one fun i hi => by rw [show monomialIndicator (support i ⊆ S) = 0 from ite_eq_right (h i hi),mul_zero,add_zero]
    · rw [show monomialIndicator (cubeAvoid support T S) = 0 from ite_eq_right h]
      unfold cubeAvoid at h
      push Not at h
      obtain ⟨i,hi,h⟩ := h
      symm
      exact prod_eq_zero hi (by rw [show monomialIndicator (support i ⊆ S)=1 from ite_eq_left h]; norm_num)
  have expansion (S : Finset X) : monomialIndicator (cubeAvoid support T S) =
      ∑ A ∈ T.powerset, (-1:ℝ)^A.card * monomialIndicator (A.biUnion support ⊆ S) := by
    rw [indicator,prod_add]
    simp only [prod_const_one,one_mul,prod_mul_distrib,prod_const,prod_ind]
    refine sum_bij (fun A _ => T \ A) (fun _ _ => mem_powerset.mpr sdiff_subset) ?_ ?_ (fun _ _ => rfl)
    · intro A hA C hC e
      simpa only [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hA),
        Finset.sdiff_sdiff_eq_self (mem_powerset.mp hC)] using congrArg (T \ ·) e
    · intro A hA
      exact ⟨T \ A,mem_powerset.mpr sdiff_subset,Finset.sdiff_sdiff_eq_self (mem_powerset.mp hA)⟩
  unfold oddsProbability oddsSum
  change (∑ S ∈ B.powerset, (∏ e ∈ S, odds e)*monomialIndicator (cubeAvoid support T S))/oddsNormaliser B odds =
    ∑ A ∈ T.powerset, (-1:ℝ)^A.card*((∑ S ∈ B.powerset, (∏ e ∈ S, odds e)*
      monomialIndicator (A.biUnion support ⊆ S))/oddsNormaliser B odds)
  simp_rw [expansion,mul_sum]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun A _ => ?_
  rw [← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun S _ => by ring

variable {n b : ℕ}

theorem cubeSupport_biUnion (R : ER.Edges n) (A : Finset (Label n b)) :
    A.biUnion (fun s => taggedCubeSupport R {s}) = taggedCubeSupport R A := by
  ext e
  cases e with
  | inl e =>
    simp only [mem_biUnion,taggedCubeSupport,singleton_biUnion,mem_union,mem_image,mem_singleton,
      Sum.inl.injEq,Sum.inr_ne_inl,and_false,exists_false,or_false,mem_sdiff]
    constructor
    · rintro ⟨s,hs,x,h,rfl⟩
      exact ⟨x,⟨⟨s,hs,h.1⟩,h.2⟩,rfl⟩
    · rintro ⟨x,⟨⟨s,hs,h⟩,hr⟩,rfl⟩
      exact ⟨s,hs,x,⟨h,hr⟩,rfl⟩
  | inr s =>
    simp [taggedCubeSupport]

theorem taggedCube_avoidLaw (R : ER.Edges n) (θ : EdgeField n) (T : Finset (Label n b))
    (γ : Label n b → ℝ) (nn : ∀ s, 0 ≤ γ s) :
    oddsProbability (taggedCube (b:=b) R) (taggedCubeOdds θ (fun s => 1-exp (-γ s)))
      (cubeAvoid (fun s => taggedCubeSupport R {s}) T) =
      (∑ G, fieldTerm R θ G*tagPenalty T (fun s => inside s.val) γ G)/fieldNormaliser R θ := by
  let z (s : Label n b) := 1-exp (-γ s)
  have zn (s : Label n b) : 0 ≤ z s := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (nn s)))
  have zs (s : Label n b) : z s < 1 := sub_lt_self _ (exp_pos _)
  rw [oddsProbability_avoid_expand,tagged_field_expand,sum_div]
  refine sum_congr rfl fun A _ => ?_
  rw [cubeSupport_biUnion,taggedCube_probability R θ z zn zs]
  have mark : (-1:ℝ)^A.card * (∏ s ∈ A, z s) = ∏ s ∈ A, (exp (-γ s)-1) := by
    rw [← prod_const,← prod_mul_distrib]
    exact prod_congr rfl fun s _ => by unfold z; ring
  rw [← mul_assoc,mark,tiltedAbsence,mul_div_assoc]

end Response.Zigzag.Replica.FibreRepair

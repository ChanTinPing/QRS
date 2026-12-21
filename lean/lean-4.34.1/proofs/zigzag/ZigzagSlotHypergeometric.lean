module

public import ZigzagSlotExtension
@[expose] public section

/-! The exponential moment of the actual top-union overlap after
prescribing cell slots. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X : Type} [DecidableEq X]

def slotOverlap (V B H : Finset X) (σ : Equiv.Perm V) : ℕ :=
  (B.filter (fun v => Slots.move σ v ∈ H)).card

set_option maxHeartbeats 850000 in
theorem fixedSlots_overlap_exp_le (V S B H : Finset X) (τ : Equiv.Perm V)
    (sv : S ⊆ V) (bv : B ⊆ V) (hv : H ⊆ V) (left : S.card < V.card) {t : ℝ} (tn : 0 ≤ t) :
    (∑ σ ∈ (univ : Finset (Equiv.Perm V)).filter (fixedSlots V S τ),
      exp (t*slotOverlap V B H σ))/((V.card-S.card).factorial:ℝ) ≤
      exp (t*S.card+(exp t-1)*((B\S).card:ℝ)*(availableSlots V S H τ).card/(V.card-S.card:ℕ)) := by
  let F := (univ : Finset (Equiv.Perm V)).filter (fixedSlots V S τ)
  let U := B \ S
  let A := availableSlots V S H τ
  let N := V.card-S.card
  let y := exp t-1
  let cost := (A.card:ℝ)/N
  have nn : 0 ≤ y := sub_nonneg.mpr (one_le_exp_iff.mpr tn)
  have Np : 0 < N := Nat.sub_pos_of_lt left
  have Cp : 0 < (N.factorial:ℝ) := by positivity
  have sv' : S.image (Slots.move τ) ⊆ V := by
    intro v h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact Slots.stable τ (sv hu)
  have ac : A.card ≤ N := by
    have sub : A ⊆ V \ S.image (Slots.move τ) := sdiff_subset_sdiff_left _ hv
    exact (card_le_card sub).trans_eq (by rw [card_sdiff_of_subset sv',card_image_of_injective _ (Slots.move τ).injective])
  have uc : U.card ≤ N := (card_le_card (sdiff_subset_sdiff_left S bv)).trans_eq (card_sdiff_of_subset sv)
  let hits (σ : Equiv.Perm V) := U.filter (fun v => Slots.move σ v ∈ H)
  have alloc (σ : Equiv.Perm V) : slotOverlap V B H σ ≤ S.card+(hits σ).card := by
    have sub : B.filter (fun v => Slots.move σ v ∈ H) ⊆ S ∪ hits σ := by
      intro v hv
      obtain ⟨hb,hh⟩ := mem_filter.mp hv
      by_cases s : v ∈ S
      · exact mem_union_left _ s
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,s⟩,hh⟩)
    exact (card_le_card sub).trans (card_union_le _ _)
  have expand (σ : Equiv.Perm V) : exp (t*(hits σ).card) =
      ∑ T ∈ U.powerset, if T ⊆ hits σ then y^T.card else 0 := by
    rw [← sum_filter]
    have e : (U.powerset.filter (fun T => T ⊆ hits σ)) = (hits σ).powerset := by
      ext T
      simp only [mem_filter,mem_powerset]
      exact ⟨And.right,fun h => ⟨h.trans (filter_subset _ _),h⟩⟩
    rw [e,mul_comm t,exp_natCast_mul]
    have e' : exp t = 1+y := by unfold y; ring
    rw [e']
    have id : (1+y)^((hits σ).card) = ∏ _v ∈ hits σ, (1+y) := (prod_const _).symm
    rw [id,show (1+y) = y+1 by ring,prod_add]
    simp only [prod_const,one_pow,mul_one]
  let M (T : Finset X) := F.filter (fun σ => T ⊆ hits σ)
  have moment (T : Finset X) (hT : T ⊆ U) :
      ((M T).card:ℝ)/((N.factorial:ℝ)) ≤ cost^T.card := by
    have dis : Disjoint S T := disjoint_of_subset_right hT disjoint_sdiff_self_right
    have sub : M T ⊆ (univ : Finset (Equiv.Perm V)).filter (fun σ =>
        fixedSlots V S τ σ ∧ ∀ v ∈ T, Slots.move σ v ∈ H) := by
      intro σ hs
      obtain ⟨hf,ht⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2,fun v hv => (mem_filter.mp (ht hv)).2⟩
    have h := (card_le_card sub).trans (fixedSlots_extension_count V S T H τ sv (hT.trans (sdiff_subset.trans bv)) dis)
    have hr : ((M T).card:ℝ) ≤ (A.card.descFactorial T.card:ℝ)*((N-T.card).factorial:ℝ) := by exact_mod_cast h
    exact (div_le_div_of_nonneg_right hr Cp.le).trans (slotFactorial_ratio Np ac ((card_le_card hT).trans uc))
  change (∑ σ ∈ F, exp (t*slotOverlap V B H σ))/(N.factorial:ℝ) ≤ _
  refine (div_le_div_of_nonneg_right (sum_le_sum (g:=fun σ => exp (t*S.card)*exp (t*(hits σ).card))
    (fun σ _ => ?_)) Cp.le).trans ?_
  · rw [← exp_add,← mul_add]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast alloc σ) tn)
  · rw [← mul_sum,mul_div_assoc]
    simp_rw [expand]
    rw [sum_comm,sum_div]
    have sm : (∑ T ∈ U.powerset, (∑ σ ∈ F, if T ⊆ hits σ then y^T.card else 0)/(N.factorial:ℝ)) ≤
        (1+y*cost)^U.card := by
      refine (sum_le_sum (g:=fun T => (y*cost)^T.card) (fun T hT => ?_)).trans_eq ?_
      · rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,mul_div_assoc,mul_pow]
        exact mul_le_mul_of_nonneg_left (moment T (mem_powerset.mp hT)) (pow_nonneg nn _)
      · conv_rhs => rw [← prod_const (s:=U),show (1+y*cost) = y*cost+1 by ring,prod_add]
        simp only [prod_const,one_pow,mul_one]
    have st : 0 ≤ y*cost := mul_nonneg nn (div_nonneg (Nat.cast_nonneg _) (by positivity))
    refine (mul_le_mul_of_nonneg_left sm (exp_pos _).le).trans ?_
    have ee := pow_le_pow_left₀ (by linarith : 0 ≤ 1+y*cost)
      (show 1+y*cost ≤ exp (y*cost) by linarith only [add_one_le_exp (y*cost)]) U.card
    rw [← exp_natCast_mul] at ee
    refine (mul_le_mul_of_nonneg_left ee (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    unfold y U cost A N
    congr 1
    ring

theorem fixedSlots_overlap_centered (V S B H : Finset X) (τ : Equiv.Perm V)
    (xp : 0 < V.card) (sv : S ⊆ V) (bv : B ⊆ V) (hv : H ⊆ V) (half : 2*S.card ≤ V.card)
    {t : ℝ} (tn : 0 ≤ t) (tl : t ≤ 1) :
    (∑ σ ∈ (univ : Finset (Equiv.Perm V)).filter (fixedSlots V S τ),
      exp (t*slotOverlap V B H σ)) ≤
      exp (t*(B.card:ℝ)*H.card/V.card+3*t*S.card+t^2*V.card)*((V.card-S.card).factorial:ℝ) := by
  have left : S.card < V.card := by omega
  apply (div_le_iff₀ (by positivity : 0 < ((V.card-S.card).factorial:ℝ))).mp
  refine (fixedSlots_overlap_exp_le V S B H τ sv bv hv left tn).trans (exp_le_exp.mpr ?_)
  let x := V.card
  let q := S.card
  let c := (B\S).card
  let d := (availableSlots V S H τ).card
  let N := x-q
  have xR : 0 < (x:ℝ) := by exact_mod_cast xp
  have nR : 0 < (N:ℝ) := by unfold N x q; exact_mod_cast Nat.sub_pos_of_lt left
  have dx : d ≤ N := by
    have sv' : S.image (Slots.move τ) ⊆ V := by
      intro v h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact Slots.stable τ (sv hu)
    have a : availableSlots V S H τ ⊆ V \ S.image (Slots.move τ) := sdiff_subset_sdiff_left _ hv
    exact (card_le_card a).trans_eq (by rw [card_sdiff_of_subset sv',card_image_of_injective _ (Slots.move τ).injective])
  have cx : c ≤ x := (card_le_card (sdiff_subset : B\S ⊆ B)).trans (card_le_card bv)
  have ef : 0 ≤ (c:ℝ)*d/N := by positivity
  have eb : (c:ℝ)*d/N ≤ x := by
    apply (div_le_iff₀ nR).mpr
    exact mul_le_mul (Nat.cast_le.mpr cx) (Nat.cast_le.mpr dx) (by positivity) (by positivity)
  have E : (c:ℝ)*d/N ≤ (B.card:ℝ)*H.card/x+2*q := by
    have hl : (H.card:ℝ) ≤ x := Nat.cast_le.mpr (card_le_card hv)
    have bn : (B.card:ℝ) ≤ 2*(N:ℝ) := by
      have e : x ≤ 2*N := by unfold N x q; omega
      exact (Nat.cast_le.mpr (card_le_card bv)).trans (by exact_mod_cast e)
    have prime : (c:ℝ)*d ≤ (B.card:ℝ)*H.card := by
      exact mul_le_mul (Nat.cast_le.mpr (card_le_card sdiff_subset))
        (Nat.cast_le.mpr (card_le_card (show availableSlots V S H τ ⊆ H from sdiff_subset)))
        (by positivity) (by positivity)
    apply (div_le_iff₀ nR).mpr
    refine prime.trans ?_
    rw [show ((B.card:ℝ)*H.card/(x:ℝ)+2*q)*(N:ℝ) =
      (((B.card:ℝ)*H.card+2*q*x)*(N:ℝ))/(x:ℝ) by field_simp]
    apply (le_div_iff₀ xR).mpr
    have eq : (N:ℝ) = (x:ℝ)-q := Nat.cast_sub (by unfold x q; omega)
    have m₁ : (B.card:ℝ)*H.card ≤ 2*(N:ℝ)*x :=
      mul_le_mul bn hl (by positivity) (by positivity)
    have m₂ := mul_le_mul_of_nonneg_right m₁ (Nat.cast_nonneg (α:=ℝ) q)
    nlinarith only [m₂,congrArg (fun v : ℝ => (B.card:ℝ)*H.card*v) eq]
  have ex := Real.exp_bound' tn tl (n:=2) (by decide)
  norm_num [Finset.sum_range_succ] at ex
  have et : exp t-1 ≤ t+t^2 := by nlinarith only [ex,sq_nonneg t]
  change t*q+(exp t-1)*c*d/N ≤ t*(B.card:ℝ)*H.card/x+3*t*q+t^2*x
  calc
    _ = t*q+(exp t-1)*((c:ℝ)*d/N) := by ring
    _ ≤ t*q+(t+t^2)*((c:ℝ)*d/N) := add_le_add_right (mul_le_mul_of_nonneg_right et ef) _
    _ ≤ _ := by
      have e := mul_le_mul_of_nonneg_left E tn
      have e' := mul_le_mul_of_nonneg_left eb (sq_nonneg t)
      calc
        _ = t*q+(t*((c:ℝ)*d/N)+t^2*((c:ℝ)*d/N)) := by ring
        _ ≤ t*q+(t*((B.card:ℝ)*H.card/x+2*q)+t^2*x) :=
          add_le_add_right (add_le_add e e') _
        _ = _ := by ring

end Response.Zigzag.Replica.FibreRepair

module

public import BookPrivateCavitySameMReservoirCrossMask
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {K : Type*} [Fintype K] [DecidableEq K]

noncomputable def weightedMask (v : K→ℝ) (b : K→Bool) : ℝ :=
  ∑ x, if b x=true then v x else 0

theorem weighted_mask_mgf (q : ℝ) (v : K→ℝ) :
    (∑ b : K→Bool, maskWeight q b * Real.exp (-weightedMask v b)) =
      ∏ x, (1-q*(1-Real.exp (-v x))) := by
  have he (b : K→Bool) : Real.exp (-weightedMask v b) =
      ∏ x, if b x=true then Real.exp (-v x) else 1 := by
    rw [weightedMask,← Finset.sum_neg_distrib,Real.exp_sum]
    exact Finset.prod_congr rfl fun x _ => by split <;> simp_all
  simp_rw [maskWeight,he,←Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (x : K) (b : Bool) =>
    (if b=true then q else 1-q)*(if b=true then Real.exp (-v x) else 1))]
  exact Finset.prod_congr rfl fun x _ => by simp [Fintype.univ_bool]; ring

theorem weighted_mask_mgf_bound (q : ℝ) (hq : 0≤q) (hq₁ : q≤1)
    (v : K→ℝ) (hv : ∀ x,0≤v x ∧ v x≤1) :
    (∑ b : K→Bool, maskWeight q b * Real.exp (-weightedMask v b)) ≤
      Real.exp (-(5/8*q*(∑ x,v x))) := by
  have hx : (1-Real.exp (-1))≥(5/8:ℝ) := by
    have he : (8/3:ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (show (0:ℝ)≤1 by norm_num) 4
      norm_num [Finset.sum_range_succ,Nat.factorial] at this ⊢
      exact this
    rw [Real.exp_neg]
    have hp := Real.exp_pos 1
    have ht : (Real.exp 1)⁻¹≤(3/8:ℝ) := (inv_le_comm₀ hp (by norm_num)).2 (by norm_num; exact he)
    linarith
  rw [weighted_mask_mgf]
  have h (x : K) : 1-q*(1-Real.exp (-v x))≤Real.exp (-(5/8*q*v x)) := by
    have hb := convexOn_exp.2 (Set.mem_univ (-1:ℝ)) (Set.mem_univ (0:ℝ))
      (hv x).1 (sub_nonneg.mpr (hv x).2) (show v x+(1-v x)=1 by ring)
    simp only [smul_eq_mul,mul_neg,mul_one,mul_zero,add_zero,Real.exp_zero] at hb
    have hc := mul_le_mul_of_nonneg_left hx (hv x).1
    have hd : (5/8:ℝ)*v x≤1-Real.exp (-v x) := by linarith
    have hh := mul_le_mul_of_nonneg_left hd hq
    linarith [Real.add_one_le_exp (-(5/8*q*v x))]
  calc
    _ ≤ ∏ x, Real.exp (-(5/8*q*v x)) := by
      apply Finset.prod_le_prod₀
      · intro x _
        nlinarith [mul_nonneg hq (Real.exp_pos (-v x)).le]
      · exact fun x _ => h x
    _ = _ := by
      rw [← Real.exp_sum,Finset.sum_neg_distrib,← Finset.mul_sum]

theorem weighted_mask_lower_tail (q : ℝ) (hq : 0≤q) (hq₁ : q≤1)
    (v : K→ℝ) (hv : ∀ x,0≤v x ∧ v x≤1) :
    (∑ b : K→Bool, if weightedMask v b < q*(∑ x,v x)/2 then maskWeight q b else 0) ≤
      Real.exp (-(q*(∑ x,v x))/8) := by
  let a := q*(∑ x,v x)
  calc
    _ ≤ ∑ b : K→Bool, Real.exp (a/2) *
        (maskWeight q b*Real.exp (-weightedMask v b)) := by
      refine Finset.sum_le_sum fun b _ => ?_
      have hw := maskWeight_nonneg q hq hq₁ b
      change (if weightedMask v b < a/2 then maskWeight q b else 0) ≤ _
      by_cases hb : weightedMask v b<a/2
      · rw [ite_eq_left hb]
        have hpos : 1 ≤ Real.exp (a/2-weightedMask v b) :=
          Real.one_le_exp (by linarith)
        rw [sub_eq_add_neg,Real.exp_add] at hpos
        have hh := mul_le_mul_of_nonneg_left hpos hw
        simpa only [mul_one,mul_left_comm] using hh
      · rw [ite_eq_right hb]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hw (Real.exp_pos _).le)
    _ ≤ Real.exp (a/2)*Real.exp (-(5/8*q*(∑ x,v x))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (weighted_mask_mgf_bound q hq hq₁ v hv) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      dsimp [a]
      ring

variable {L : Type*} [Fintype L] [DecidableEq L]

theorem maskWeight_total (q : ℝ) : (∑ b : K→Bool, maskWeight q b)=1 := by
  rw [show (∑ b : K→Bool, maskWeight q b) =
    ∏ x : K,∑ t : Bool, (if t=true then q else 1-q) from
      (Fintype.prod_sum (fun (_ : K) (t : Bool) => if t=true then q else 1-q)).symm]
  have he : (∑ t : Bool,(if t=true then q else 1-q))=1 := by simp [Fintype.univ_bool]
  simp

noncomputable def freedRoster (S : Finset L) (leg : L→K) (x : K→Bool) : Finset L :=
  S.filter (fun y => x (leg y)=true)

noncomputable def legLoad (S : Finset L) (leg : L→K) (w : K) : ℝ :=
  ((S.filter fun y => leg y=w).card:ℝ)

omit [Fintype L] [DecidableEq L] in
theorem legLoad_sum_over (S : Finset L) (leg : L→K) (x : K→Bool) :
    (∑ w, if x w=true then legLoad S leg w else 0) = (freedRoster S leg x).card := by
  unfold legLoad freedRoster
  simp only [Finset.card_filter,Nat.cast_sum]
  simp_rw [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have h (w : K) : (if x w=true then ∑ y∈S, (if leg y=w then (1:ℝ) else 0) else 0) =
      ∑ y∈S, if leg y=w then (if x w=true then (1:ℝ) else 0) else 0 := by
    by_cases hx : x w=true
    · simp [hx]
    · simp [hx]
  simp_rw [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => by
    rw [Finset.sum_ite_eq]
    simp

omit [Fintype L] [DecidableEq L] in
theorem weightedMask_legLoad (S : Finset L) (leg : L→K) (x : K→Bool) (B : ℝ) :
    weightedMask (fun w => legLoad S leg w/B) x = (freedRoster S leg x).card/B := by
  unfold weightedMask
  rw [← legLoad_sum_over S leg x,Finset.sum_div]
  exact Finset.sum_congr rfl fun w _ => by split <;> simp_all

omit [Fintype L] [DecidableEq L] in
theorem mask_freed_lower_tail (S : Finset L) (leg : L→K) (B q : ℝ)
    (hB : 0<B) (hload : ∀ w,legLoad S leg w≤B) (hq : 0≤q) (hq₁ : q≤1) :
    (∑ x : K→Bool, if (freedRoster S leg x).card < q*S.card/2 then maskWeight q x else 0) ≤
      Real.exp (-(q*S.card)/(8*B)) := by
  have h := weighted_mask_lower_tail q hq hq₁ (fun w => legLoad S leg w/B)
    (fun w => ⟨div_nonneg (by unfold legLoad; positivity) hB.le,
      (div_le_iff₀ hB).mpr (by simpa using hload w)⟩)
  have hs : (∑ w,legLoad S leg w/B)=(S.card:ℝ)/B := by
    rw [← Finset.sum_div]
    simpa [freedRoster] using congrArg (fun x:ℝ=>x/B) (legLoad_sum_over S leg (fun _ => true))
  simp_rw [hs,weightedMask_legLoad] at h
  have hex : -(q*((S.card:ℝ)/B))/8 = -(q*S.card)/(8*B) := by field_simp
  rw [hex] at h
  have ht (x : K→Bool) : ((freedRoster S leg x).card:ℝ)/B < q*((S.card:ℝ)/B)/2 ↔
    (freedRoster S leg x).card < q*S.card/2 := by
    rw [show q*((S.card:ℝ)/B)/2=(q*S.card/2)/B by ring, div_lt_div_iff_of_pos_right hB]
  simpa only [ht] using h

theorem mask_two_exposure_lower_tail (S : Finset L) (leg : L→K) (B q : ℝ)
    (hB : 0<B) (hload : ∀ w,legLoad S leg w≤B) (hq : 0≤q) (hq₁ : q≤1) :
    (∑ x : K→Bool,∑ y : L→Bool,
      if (maskCard (freedRoster S leg x) y:ℝ)<q^2*S.card/4
      then maskWeight q x*maskWeight q y else 0) ≤
      Real.exp (-(q*S.card)/(8*B)) + Real.exp (-(q^2*S.card)/16) := by
  let bad (x : K→Bool) := ((freedRoster S leg x).card:ℝ)<q*S.card/2
  let f (x : K→Bool) := ∑ y : L→Bool,
    if (maskCard (freedRoster S leg x) y:ℝ)<q^2*S.card/4 then maskWeight q y else 0
  have hF (x : K→Bool) : f x≤1 := by
    rw [← maskWeight_total (K:=L) q]
    refine Finset.sum_le_sum fun y _ => ?_
    split
    · rfl
    · exact maskWeight_nonneg q hq hq₁ y
  have hG (x : K→Bool) (hx : ¬bad x) : f x≤ Real.exp (-(q^2*S.card)/16) := by
    have hh : q*S.card/2≤(freedRoster S leg x).card := le_of_not_gt hx
    have hh' := mul_le_mul_of_nonneg_left hh hq
    refine (mask_lower_tail_of_roster q hq hq₁ _ (q^2*S.card/4) (by rw [pow_two]; linarith)).trans_eq ?_
    congr 1
    ring
  calc
    _ = ∑ x : K→Bool, maskWeight q x*f x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by split <;> simp_all
    _ ≤ ∑ x : K→Bool, ((if bad x then maskWeight q x else 0)+
        maskWeight q x*Real.exp (-(q^2*S.card)/16)) := by
      apply Finset.sum_le_sum
      intro x _
      have hw := maskWeight_nonneg q hq hq₁ x
      by_cases hb : bad x
      · rw [ite_eq_left hb]
        have hi := mul_le_mul_of_nonneg_left (hF x) hw
        nlinarith [mul_nonneg hw (Real.exp_pos (-(q^2*S.card)/16)).le]
      · rw [ite_eq_right hb, zero_add]
        exact mul_le_mul_of_nonneg_left (hG x hb) hw
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,maskWeight_total,one_mul]
      exact add_le_add_left (mask_freed_lower_tail S leg B q hB hload hq hq₁) _

end JSP960.BookPrivateCavity.SameM.Reservoir


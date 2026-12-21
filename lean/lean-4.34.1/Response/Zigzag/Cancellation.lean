module

public import Response.Zigzag.Generic
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Hazard
open Residue
variable {n b q k : ℕ} {S V : Block n} {P : Finset (Block n)}
  {Y : Finset (Label n b)} {w d c z : ℝ}

def Law (Y : Finset (Label n b)) (V : Block n) (k : ℕ) (c z : ℝ) :=
  ∀ P ∈ parts V b k, (survival Y P:ℝ) ≤
    (fibre Y).card * (exp (z*k-c*(internal P).card) *
      (2*exp c)^(internal P ∩ Zigzag.holes Y).card * ∏ D ∈ P, fair D)

theorem corrected (g : Cover.Good n b) (he : expected n (b+1) ≤ expected n b)
    (hk : k ≤ n) (hb : 4 ≤ b) (hw : Y.card ≤ w) (hc : dirt Y ≤ d)
    (hz : toll n b w d ≤ z*k) : Law Y V k (Uniform.intensity n b) z := by
  intro P hp
  let F := internal P \ Zigzag.holes Y
  let m := (internal P ∩ Zigzag.holes Y).card
  let a := Uniform.intensity n b
  have hd : Disjoint F (Zigzag.holes Y) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
  have hu := upper g he hp (show F ⊆ internal P from sdiff_subset) hk hb hd hw hc
  have hh : ∑ s ∈ generic Y F, debit Y s ≤ z*k-a*(internal P).card + m*a := by
    have hh : (F.card:ℝ)+m = (internal P).card := by
      exact_mod_cast card_sdiff_add_card_inter (internal P) (Zigzag.holes Y)
    rw [← hh]
    unfold a
    linarith
  refine le_trans (conditional Y (internal_pairs P)) ?_
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh) (by positivity)) (by positivity)) ?_
  have hs : (internal P).card = F.card+m := (card_sdiff_add_card_inter _ _).symm
  simp only [fair,prod_inv_distrib,prod_pow_eq_pow_sum,← internal_card hp]
  change ((fibre Y).card:ℝ) * exp (z*k-a*(internal P).card + m*a) / 2^F.card ≤
    (fibre Y).card * (exp (z*k-a*(internal P).card) * (2*exp a)^m * ((2:ℝ)^(internal P).card)⁻¹)
  rw [exp_add _ ((m:ℝ)*a),exp_natCast_mul,mul_pow,hs,pow_add]
  exact le_of_eq (by field_simp)

theorem room (hp : P ∈ parts V b k) : V.card ≤ k*b := by
  obtain ⟨hu,hc,hv,_⟩ := mem_filter.mp hp
  rw [← hv,← hc,← smul_eq_mul,← sum_const]
  refine le_trans card_biUnion_le (sum_le_sum (fun D hd =>
    (mem_Ico.mp (mem_filter.mp (mem_powerset.mp hu hd)).2).2.le))

def rebate (z c : ℝ) (D : Block n) := exp (z-c*D.card.choose 2)

theorem law_bound (h : Law Y V k c z) (hc : 0 ≤ c) (σ : Equiv.Perm V) (hp : P ∈ parts V b k) :
    (survival Y (Slots.rename σ.symm P):ℝ) ≤
      (fibre Y).card * (Slots.bound P (Slots.supports (Zigzag.holes Y) V)
        (Slots.activity (Zigzag.holes Y) (2*exp c)) (rebate z c) σ * ∏ D ∈ P, fair D) := by
  refine le_trans (h _ (Slots.legal σ.symm hp)) ?_
  rw [Slots.fair_same]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
    (prod_nonneg fun D _ => by unfold fair; positivity)) (by positivity)
  have he : exp (z*k-c*(internal (Slots.rename σ.symm P)).card) =
      ∏ i : P, rebate z c i.val := by
    rw [internal_card (Slots.legal σ.symm hp),Slots.rename,sum_image (Slots.block_inj _).injOn]
    simp only [card_image_of_injective _ (Slots.move σ.symm).injective,rebate]
    rw [← Real.exp_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,(mem_filter.mp hp).2.1,
      nsmul_eq_mul,← mul_sum,← Nat.cast_sum]
    rw [show ∑ i : P, i.val.card.choose 2 = ∑ D ∈ P, D.card.choose 2 from
      sum_attach P (fun D => D.card.choose 2)]
    rw [mul_comm z]
  have hu : 1 ≤ 2*exp c := by linarith [add_one_le_exp c]
  refine le_trans (mul_le_mul_of_nonneg_left (Slots.multi _ σ hp hu) (exp_pos _).le) ?_
  rw [he,Slots.bound,Slots.bound,← prod_mul_distrib]
  apply le_of_eq
  apply prod_congr rfl
  intro i _
  simp [Slots.localSum,mul_sum]
end Hazard
#print axioms Hazard.law_bound

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Hazard
open Residue
variable {n b q k j : ℕ} {S V : Block n} {P : Finset (Block n)}
  {Y : Finset (Label n b)} {H : ER.Edges n} {r c z : ℝ}

theorem shift_price (hc : 0 ≤ c) (hb : c*b ≤ r/2) (hs : S.card ≤ b) :
    Slots.activity H (2*exp c) S ≤ Slots.activity H 2 S * exp ((r/2)*S.card) := by
  unfold Slots.activity
  have hr : 0 ≤ r := by linarith [mul_nonneg hc (Nat.cast_nonneg (α := ℝ) b)]
  split
  · rw [one_mul]
    exact one_le_exp_iff.mpr (by positivity)
  let m := (Slots.marked H S).card
  by_cases hm : m = 0
  · change (2*exp c)^m-1 ≤ ((2:ℝ)^m-1)*_
    simp [hm]
  have hm' : 2*m ≤ b*S.card := by
    have hh := card_le_card (show Slots.marked H S ⊆ inside S from inter_subset_left)
    rw [inside_size] at hh
    refine le_trans (Nat.mul_le_mul_left 2 hh) ?_
    have he := Nat.choose_two_right S.card
    rw [he]
    have := Nat.mul_div_le (S.card*(S.card-1)) 2
    nlinarith [Nat.mul_le_mul_left S.card (show S.card-1 ≤ b by omega)]
  have he : exp (m*c)*exp (m*c) ≤ exp (r/2*S.card) := by
    rw [← exp_add,exp_le_exp]
    have h' : (2:ℝ)*m ≤ b*S.card := by exact_mod_cast hm'
    linarith [mul_le_mul_of_nonneg_left h' hc,
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) S.card)]
  have ht : 2 ≤ (2:ℝ)^m := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ m)
  have hx : 1 ≤ exp (m*c) := one_le_exp_iff.mpr (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ (2:ℝ)^m-1))
  rw [mul_pow,← exp_natCast_mul]
  change 2^m*exp (m*c)-1 ≤ _
  have hh : 1 ≤ (2^m-1)*exp (m*c) :=
    one_le_mul_of_one_le_of_one_le (by linarith) hx
  linarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hh)]

theorem shift_factor (hc : 0 ≤ c) (hb : c*b ≤ r/2) (hr : r ≤ 0.001)
    (hj : j < b) (H : ER.Edges n) (V : Block n) (a : Block n → ℕ) (i : Bool)
    (ha : ∀ S, a S ≤ S.card) :
    Slots.factor (Slots.supports H V) j (Slots.activity H (2*exp c))
      (Slots.price V.card 0.0005 (r/2) a i) ≤ Slots.weight H V 0.001 r a i j := by
  apply sum_le_sum
  intro S _
  by_cases hs : S.card ≤ b
  · have hh := shift_price (H := H) hc hb hs
    have hu : exp (r/2*S.card)*Slots.price V.card 0.0005 (r/2) a i S ≤
        Slots.price V.card 0.001 r a i S := by
      cases i
      · simp only [Slots.price,Bool.false_eq_true,ite_false]
        rw [mul_comm _ (S.card:ℝ),exp_natCast_mul,← mul_pow,← mul_div_assoc,← exp_add,
          show r/2+r/2 = r by ring]
      simp only [Slots.price,ite_true]
      have ht : r/2*S.card = (a S:ℝ)*(r/2) + ((S.card-a S:ℕ):ℝ)*(r/2) := by
        rw [Nat.cast_sub (ha S)]
        ring
      rw [ht,exp_add,exp_natCast_mul,exp_natCast_mul,mul_mul_mul_comm,← mul_pow,← mul_pow,
        ← mul_div_assoc,← mul_div_assoc,← exp_add,← exp_add]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      all_goals exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by positivity)) _
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh (by positivity)) (by unfold Slots.price;split <;> positivity)) ?_
    rw [mul_right_comm _ (exp _),mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (mul_nonneg (Slots.activity_nn (by norm_num) _) (by positivity))
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : j < S.card)]
  simp
end Hazard

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Hazard
open Residue Slots
variable {n b q k j : ℕ} {S V : Block n} {P : Finset (Block n)}
  {Y : Finset (Label n b)} {H : ER.Edges n} {r c z t : ℝ}

theorem tilted_control (hx : 0 < V.card) (hr : r ≤ 0.001) (hc : 0 ≤ c)
    (hb : c*b ≤ r/2) (ht : 4 ≤ t) (h : Law Y V k c z)
    (hs : sparse (Zigzag.holes Y) V b k (Short.score Y))
    {l u : ℝ} (hl : k*l ≤ t/4) (hu : k*u ≤ 0.0005*(V.card*(r/2)))
    (hw : ∀ j ∈ Ico 1 b, ∀ i : Bool, weight (Zigzag.holes Y) V 0.001 r (Short.score Y) i j ≤
      exp ((if i then u else l) - (z - c*j.choose 2))) :
    control Y V k (t/2) := by
  let H := Zigzag.holes Y
  let a := Short.score Y
  let w := activity H (2*exp c)
  let q := Slots.price (V.card) 0.0005 (r/2) a
  have ha (S) : a S ≤ S.card := by unfold a Short.score;split <;> omega
  have he (S) (hS : S ∈ supports H V) := mem_powerset.mp (mem_filter.mp hS).1
  have hp (i) (S : Block n) : 0 ≤ q i S := by unfold q Slots.price;split <;> positivity
  have hw' (S) : 0 ≤ w S := activity_nn (by linarith [add_one_le_exp c]) S
  refine sufficient Y V k (t/2) (supports H V) w (rebate z c)
    (Slots.charge V.card 0.0005 (r/2)) q he hw' (fun _ => (exp_pos _).le)
    (fun i => by unfold Slots.charge; split <;> positivity) hp ?_ ?_ (fun _ hP σ => law_bound h hc σ hP)
  · intro P hP S hS σ hσ
    have hd := admissible hP σ hσ
    refine denominator hx (by linarith : r/2 ≤ 1/2) (by norm_num : (0:ℝ) ≤ 0.0005) a ha S
      (fun i => he _ (hS i)) hd (hs P hP S hS hd ?_)
    intro i
    have hh : (S i).card ≤ i.val.card :=
      card_le_card_of_injOn (move σ) (fun x hx => hσ i x hx) (move σ).injective.injOn
    exact hh.trans_lt (mem_Ico.mp (mem_filter.mp
      (mem_powerset.mp (mem_filter.mp hP).1 i.property)).2).2
  intro P hP
  let W (j : Bool) (i : P) := factor (supports H V) i.val.card (fun S => rebate z c i.val*w S) (q j)
  have he' (j : Bool) (i : P) : W j i ≤ exp (if j then u else l) := by
    have hi := (mem_filter.mp (mem_powerset.mp (mem_filter.mp hP).1 i.property)).2
    have hh := (shift_factor hc hb hr (mem_Ico.mp hi).2 H V a j ha).trans (hw _ hi j)
    have hd : W j i = rebate z c i.val * factor (supports H V) i.val.card w (q j) := by
      unfold W factor
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      ring
    rw [hd]
    refine le_trans (mul_le_mul_of_nonneg_left hh ((exp_pos _).le)) ?_
    rw [rebate,← exp_add]
    exact exp_le_exp.mpr (by split <;> linarith)
  refine combined V.card k ht W ?_ ((Fintype.card_coe _).trans (mem_filter.mp hP).2.1) hl hu
    (fun i => he' false i) (fun i => he' true i)
  exact fun j i => sum_nonneg fun S _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (hw' S)) (by positivity)) (hp j S)
end Hazard
#print axioms Hazard.tilted_control

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Hazard
open Residue
variable {n b q k j : ℕ} {S V : Block n} {P : Finset (Block n)}
  {Y : Finset (Label n b)} {H : ER.Edges n} {r c z t W : ℝ} {G : Graph n}

theorem density (hn : 0 < n) (hb : 1 ≤ b) (hx : n ≤ 2*V.card)
    (hg : G ∉ Uniform.atypical n b W) :
    ((Slots.marked (Zigzag.holes (seen G b)) V).card:ℝ) / V.card.choose 2 ≤
      Uniform.intensity n b + W/n := by
  have hh : |(n:ℝ)*(Uniform.holes b G ∩ inside V).card / V.card.choose 2 -
      Uniform.intensity n b * n| < W := by
    by_contra! h
    exact hg (mem_filter.mpr ⟨mem_univ _,V,hx,n,Nat.le_mul_of_pos_right _ hb,h⟩)
  rw [Slots.marked,inter_comm]
  change ((Uniform.holes b G ∩ inside V).card:ℝ) / V.card.choose 2 ≤ _
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  rw [mul_add,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),← mul_div_assoc]
  linarith [(abs_lt.mp hh).2]

theorem adjusted (hx : 2 ≤ V.card) (r : ℝ) (Y : Finset (Label n b)) (j : ℕ) :
    Slots.pairFee Y V r false j ≤
      ((Slots.marked (Zigzag.holes Y) V).card:ℝ) / V.card.choose 2 * exp (2*r) * j.choose 2 := by
  let m := (Slots.marked (Zigzag.holes Y) V).card
  have hv := Nat.choose_pos hx
  have he : 2*(V.card.choose 2:ℝ) ≤ (V.card:ℝ)^2 := by
    rw [Nat.cast_choose_two]
    nlinarith [Nat.cast_nonneg (α := ℝ) V.card]
  have hs : 0 < V.card := by omega
  have hr : exp (2*r) = exp r ^ 2 := by rw [two_mul,exp_add,sq]
  simp only [Slots.pairFee,Slots.unit,Bool.false_eq_true,ite_false,hr,div_pow,
    Nat.descFactorial_eq_factorial_mul_choose,show Nat.factorial 2 = 2 from rfl,Nat.cast_mul,
    Nat.cast_ofNat]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left he
    (show (0:ℝ) ≤ (Slots.marked (Zigzag.holes Y) V).card * j.choose 2 by positivity)]
end Hazard

namespace Hazard
open Residue
variable {n b q k j : ℕ} {S V : Block n} {P : Finset (Block n)}
  {Y : Finset (Label n b)} {H : ER.Edges n} {r c z t W : ℝ} {G : Graph n}

def gap (n b : ℕ) (r W : ℝ) :=
  (4*r*coef n b + 2*W/n) * (b:ℝ)^2

theorem subtract (hn : 0 < n) (hb : 1 ≤ b) (hbn : b ≤ n) (hx : n ≤ 2*V.card)
    (hx' : 2 ≤ V.card) (hg : G ∉ Uniform.atypical n b W) (hW : 0 ≤ W)
    (hr : 0 ≤ r) (hr' : r ≤ 0.001) (hj : j < b) (hb' : 2 ≤ b) :
    Slots.pairFee (seen G b) V r false j ≤
      Uniform.intensity n b * j.choose 2 + gap n b r W := by
  let c := Uniform.intensity n b
  have hc : 0 ≤ c := by unfold c Uniform.intensity expected;positivity
  have hh : exp (2*r) ≤ 1+4*r := by
    have he := add_one_le_exp (-(2*r))
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at he
    apply le_of_mul_le_mul_left _ (show 0 < 1-2*r by linarith)
    nlinarith
  have ht : (c+W/n)*exp (2*r) ≤ c+(4*r*coef n b + 2*W/n) := by
    have he : c ≤ coef n b := kappa_upper hbn hb'
    have hw : 0 ≤ W/n := by positivity
    rw [add_mul]
    linarith [mul_le_mul_of_nonneg_left hh hc,mul_le_mul_of_nonneg_left he hr,
      mul_le_mul_of_nonneg_left (show exp (2*r) ≤ 2 by linarith) hw,
      show 2*W/n = 2*(W/n) by ring]
  refine le_trans (adjusted hx' r (seen G b) j) ?_
  have hd := density hn hb hx hg
  refine le_trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hd (exp_pos _).le).trans ht) (by positivity)) ?_
  rw [add_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by unfold coef expected; positivity))
  exact_mod_cast (Nat.choose_le_pow j 2).trans (Nat.pow_le_pow_left hj.le 2)
end Hazard
#print axioms Hazard.subtract

namespace Hazard
open Residue
variable {n b q k j : ℕ} {S V : Block n} {P : Finset (Block n)}
  {Y : Finset (Label n b)} {H : ER.Edges n} {r c z t W w d : ℝ} {G : Graph n}

structure Ready (n b : ℕ) (r z t W w d : ℝ) : Prop where
  good : Cover.Good n b
  next : expected n (b+1) ≤ expected n b
  size : 50 ≤ b
  small : 0 ≤ r
  tiny : r ≤ 0.001
  credit : 0 ≤ z
  target : 4 ≤ t
  width : 0 ≤ W
  pay : toll n b w d * (2*b) ≤ z*n
  move : coef n b*b ≤ r/2
  low : z + gap n b r W + (n:ℝ)^(-(0.82:ℝ)) ≤ t/(4*n)
  high : z + Slots.rough n b w + (n:ℝ)^(-(0.35:ℝ)) ≤ 0.0002*r

structure Typical (b : ℕ) (G : Graph n) (W w d : ℝ) : Prop where
  clean : G ∉ Short.fail n b
  tails : G ∉ Cover.tails n b
  regular : G ∉ Uniform.atypical n b W
  count : (seen G b).card ≤ w
  dust : dirt (seen G b) ≤ d

theorem control (h : Ready n b r z t W w d) (hg : Typical b G W w d)
    (hx : 949*n ≤ 1000*V.card) (hk : k ≤ n) :
    Residue.control (seen G b) V k (t/2) := by
  have hb := h.size
  have hbn := h.good.size.le
  have hn : 0 < n := by omega
  have hm : 0 ≤ Uniform.intensity n b := by unfold Uniform.intensity expected;positivity
  have hh : Uniform.intensity n b * b ≤ r/2 := le_trans
    (mul_le_mul_of_nonneg_right (kappa_upper hbn (by omega)) (by positivity)) h.move
  have hs : Slots.sparse (Zigzag.holes (seen G b)) V b k (Short.score (seen G b)) := by
    by_contra he
    exact hg.clean (mem_filter.mpr ⟨mem_univ _,V,k,hx,he⟩)
  have hl : Law (seen G b) V k (Uniform.intensity n b) z := by
    intro P hp
    have hh := room hp
    have hv : (n:ℝ) ≤ 2*k*b := by exact_mod_cast (show n ≤ 2*k*b by rw [mul_assoc];omega)
    have hu : toll n b w d ≤ z*k := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ)<2*b by positivity)
      linarith [h.pay,mul_le_mul_of_nonneg_left hv h.credit]
    exact corrected h.good h.next hk (by omega) hg.count hg.dust hu P hp
  refine tilted_control (by omega) h.tiny hm hh h.target hl hs (l := t/(4*n)) (u := 0.0002*r) ?_ ?_ ?_
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (show (0:ℝ) ≤ t by linarith [h.target])]
  · have hx' : (949:ℝ)*k ≤ 1000*V.card := by
      exact_mod_cast (show 949*k ≤ 1000*V.card by omega)
    linarith [mul_le_mul_of_nonneg_right hx' h.small,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) V.card) h.small]
  intro j hj i
  have hj' := (mem_Ico.mp hj).2
  refine le_trans (Slots.weight_bound hn hx h.tiny (seen G b) i hj') (le_trans ?_ (add_one_le_exp _))
  cases i
  · have hu : Cover.tail (seen G b) (Slots.cheap false) (Slots.dear false) (b-1) ≤ (n:ℝ)^(-(0.82:ℝ)) := by
      by_contra! h'
      exact hg.tails (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h'⟩))
    simp only [Bool.false_eq_true,ite_false]
    linarith [h.low,subtract hn (by omega) hbn (by omega : n ≤ 2*V.card) (by omega)
      hg.regular h.width h.small h.tiny hj' (by omega)]
  have hu : Cover.tail (seen G b) (Slots.cheap true) (Slots.dear true) (b-1) ≤ (n:ℝ)^(-(0.35:ℝ)) := by
    by_contra! h'
    exact hg.tails (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h'⟩))
  simp only [ite_true]
  linarith [h.high,Slots.rough_bound hn hx h.tiny hg.count true hj',
    mul_nonneg hm (Nat.cast_nonneg (α := ℝ) (j.choose 2))]
end Hazard
#print axioms Hazard.control

end Response.Zigzag.Replica
end

module

public import CriticalQueryActualLateNativeTFLabels
public import CriticalQueryReferenceVetoStability
@[expose] public section

/-! Density mismatch pays a square-root-of-sample-size cost, not the
union bound over a separate coupling of every possible edge. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section

theorem native_sqrt_prod {I : Type*} (s : Finset I) (f : I→ℝ) (h : ∀ i∈s,0≤f i) :
    √(∏ i∈s,f i)=∏ i∈s,√(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,Real.sqrt_mul (h i (mem_insert_self i s))]
    exact congrArg (fun t=>√(f i)*t) (ih (fun x hx=>h x (mem_insert_of_mem hx)))

theorem native_bit_field_affinity {I : Type*} [Fintype I] [DecidableEq I]
    (p q : ℝ) (hp : 0≤p) (hp1 : p≤1) (hq : 0≤q) (hq1 : q≤1) :
    aff (bitField (E:=I) p hp hp1) (bitField (E:=I) q hq hq1)=
      (√p*√q+√(1-p)*√(1-q))^(Fintype.card I) := by
  unfold aff
  change (∑ w : I→Bool,√(∏ i,bernWeight p (w i))*√(∏ i,bernWeight q (w i)))=_
  have h (a : ℝ) (h₀ : 0≤a) (h₁ : a≤1) (w : I→Bool) :
      √(∏ i,bernWeight a (w i))=∏ i,√(bernWeight a (w i)) :=
    native_sqrt_prod univ _ (fun i _=>by cases w i <;> simp [bernWeight,h₀,h₁])
  simp_rw [h p hp hp1,h q hq hq1,←prod_mul_distrib]
  rw [←Fintype.piFinset_univ,sum_prod_piFinset (univ : Finset Bool)
    (fun _ : I=>fun b=>√(bernWeight p b)*√(bernWeight q b))]
  simp [Fintype.sum_bool,bernWeight,add_comm]

theorem native_square_root_gap (p q : ℝ) (hp : 0≤p) (hq : 0<q) :
    (√p-√q)^2≤(p-q)^2/q := by
  apply (le_div_iff₀ hq).mpr
  have h₀ : q≤(√p+√q)^2 := by
    nlinarith only [Real.sq_sqrt hq.le,sq_nonneg (√p),
      mul_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg q)]
  have hs := mul_le_mul_of_nonneg_left h₀ (sq_nonneg (√p-√q))
  have he : (√p-√q)*(√p+√q)=p-q := by nlinarith only [Real.sq_sqrt hp,Real.sq_sqrt hq.le]
  calc
    _ ≤ (√p-√q)^2*(√p+√q)^2 := hs
    _ = (p-q)^2 := by rw [←mul_pow,he]

theorem native_bit_field_hsq_rate {I : Type*} [Fintype I] [DecidableEq I]
    (p q : ℝ) (hp : 0≤p) (hp1 : p≤1) (hq : 0<q) (hq1 : q<1) :
    hsq (bitField (E:=I) p hp hp1) (bitField (E:=I) q hq.le hq1.le)≤
      (Fintype.card I:ℝ)*(p-q)^2/(q*(1-q)) := by
  let c := √p*√q+√(1-p)*√(1-q)
  have hc : 0≤c := by unfold c; positivity
  have he : 2*(1-c)=(√p-√q)^2+(√(1-p)-√(1-q))^2 := by
    unfold c
    nlinarith only [Real.sq_sqrt hp,Real.sq_sqrt hq.le,
      Real.sq_sqrt (sub_nonneg.mpr hp1),Real.sq_sqrt (sub_nonneg.mpr hq1.le)]
  have hc1 : c≤1 := by nlinarith only [he,sq_nonneg (√p-√q),sq_nonneg (√(1-p)-√(1-q))]
  have hd : 2*(1-c)≤(p-q)^2/(q*(1-q)) := by
    rw [he]
    have h := add_le_add (native_square_root_gap p q hp hq)
      (native_square_root_gap (1-p) (1-q) (sub_nonneg.mpr hp1) (sub_pos.mpr hq1))
    convert h using 1
    field_simp [hq.ne', (sub_pos.mpr hq1).ne']
    ring
  rw [hsq_aff,native_bit_field_affinity]
  change 2-2*c^Fintype.card I≤_
  calc
    _ = 2*(1-c^Fintype.card I) := by ring
    _ ≤ 2*((Fintype.card I:ℝ)*(1-c)) :=
      mul_le_mul_of_nonneg_left (one_sub_pow_le_n_mul c hc hc1 _) (by norm_num)
    _ = (Fintype.card I:ℝ)*(2*(1-c)) := by ring
    _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)

theorem native_eventProb_tv {A : Type*} [Fintype A] (P Q : FiniteLaw A)
    (d : ℝ) (h : EventTVBound P.mass Q.mass d) (B : A→Prop) :
    |eventProb P B-eventProb Q B|≤d := by
  classical
  unfold eventProb
  simpa only [←sum_filter] using h (univ.filter B)

theorem native_conditioned_ratio_tv {A : Type*} [Fintype A]
    (P Q : FiniteLaw A) (C B : A→Prop) (d γ : ℝ)
    (hd : EventTVBound P.mass Q.mass d) (hγ : 0<γ) (hC : γ≤eventProb P C)
    (hQ : 0<eventProb Q C) :
    |eventProb P (fun x=>C x ∧ B x)/eventProb P C-
      eventProb Q (fun x=>C x ∧ B x)/eventProb Q C|≤2*d/γ := by
  let x := eventProb P (fun v=>C v∧B v)
  let y := eventProb Q (fun v=>C v∧B v)
  let a := eventProb P C
  let b := eventProb Q C
  have ha : 0<a := hγ.trans_le hC
  have hy : 0≤y/b := div_nonneg (eventProb_nonneg _ _) hQ.le
  have hy1 : y/b≤1 := (div_le_one hQ).mpr (eventProb_mono _ _ _ (fun _ h=>h.1))
  have hb : |a-b|≤d := native_eventProb_tv P Q d hd C
  have hx : |x-y|≤d := native_eventProb_tv P Q d hd _
  have hpos : 0≤d := (abs_nonneg _).trans hx
  change |x/a-y/b|≤_
  have hI : x/a-y/b=((x-y)-(y/b)*(a-b))/a := by
    field_simp [ha.ne',hQ.ne']; ring
  rw [hI,abs_div,abs_of_pos ha]
  apply (div_le_div_of_nonneg_left (by positivity : 0≤2*d) hγ hC).ge.trans' ?_
  apply div_le_div_of_nonneg_right _ ha.le
  calc
    _ ≤ |x-y|+|(y/b)*(a-b)| := abs_sub _ _
    _ = |x-y|+(y/b)*|a-b| := by rw [abs_mul,abs_of_nonneg hy]
    _ ≤ d+1*d := add_le_add hx (mul_le_mul hy1 hb (abs_nonneg _) (by norm_num))
    _ = 2*d := by ring

#print axioms native_bit_field_hsq_rate
#print axioms native_conditioned_ratio_tv
end
end JSP960.CriticalQuery.FixedSample

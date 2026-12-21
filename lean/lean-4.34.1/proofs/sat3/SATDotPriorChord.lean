module

public import SATDotMomentPriorBill
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
@[expose] public section

/-! Interpolate the same positive-power moments by convex chords before
taking the scalar Gram cost. No second selected prior is constructed. -/
noncomputable section
namespace Response.SATSign.DotMoment
open MeasureTheory Finset Filter Set
open Response.ER (Law UnitInterval)
open Response.SATModel (moment moment_mem)
open Response.SATModel.Field (Row endpoints)
open Response.SATSign (orbitRows ceilDiv)

private theorem power_chord {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (ha : 0 < a)
    {i : ℕ} (hi : i ≤ b) (hb : 0 < b) :
    (b:ℝ)*x^(a+i) ≤ ((b:ℝ)-i)*x^a+(i:ℝ)*x^(a+b) := by
  rcases eq_or_lt_of_le hx with h | h
  · subst x
    simp only [zero_pow (Nat.ne_of_gt ha),zero_pow (by omega : a+i≠0),zero_pow (by omega : a+b≠0),mul_zero,add_zero]
    exact le_rfl
  have R : (0:ℝ) < b := by exact_mod_cast hb
  have H : (i:ℝ) ≤ b := by exact_mod_cast hi
  let η := (i:ℝ)/b
  have h₀ : 0 ≤ η := by unfold η; positivity
  have h₁ : η ≤ 1 := (div_le_one R).mpr H
  have hη : (1-η)*(a:ℝ)+η*((a:ℝ)+b)=((a:ℝ)+i) := by unfold η; field_simp [R.ne']; ring
  have hz := (convexOn_rpow_left h).2 (Set.mem_univ (a:ℝ)) (Set.mem_univ ((a:ℝ)+b))
    (sub_nonneg.mpr h₁) h₀ (by ring : 1-η+η=1)
  simp only [smul_eq_mul] at hz
  rw [hη,← Nat.cast_add,← Nat.cast_add,Real.rpow_natCast,Real.rpow_natCast,Real.rpow_natCast] at hz
  have ht := mul_le_mul_of_nonneg_left hz R.le
  have he : (b:ℝ)*((1-η)*x^a+η*x^(a+b))=((b:ℝ)-i)*x^a+(i:ℝ)*x^(a+b) := by unfold η; field_simp [R.ne']
  rwa [he] at ht

theorem curve_moment_chord (P : Law) {a b i : ℕ} (ha : 0 < a) (hi : i ≤ b) (hb : 0 < b) :
    (b:ℝ)*moment P (a+i) ≤ ((b:ℝ)-i)*moment P a+(i:ℝ)*moment P (a+b) := by
  let f (j : ℕ) (x : UnitInterval) := x.val^j
  have hf (j : ℕ) : Integrable (f j) P.toMeasure := Response.SAT.compact_int (continuous_subtypeVal.pow _)
  have h := integral_mono ((hf (a+i)).const_mul (b:ℝ))
    (((hf a).const_mul ((b:ℝ)-i)).add ((hf (a+b)).const_mul (i:ℝ)))
    (fun x : UnitInterval => power_chord x.property.1 ha hi hb)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add ((hf a).const_mul _) ((hf (a+b)).const_mul _),
    integral_const_mul,integral_const_mul] at h
  exact h

def chordInt (r s : Row) (i : ℕ) : ℤ :=
  let b := s.1-r.1
  ceilDiv (((b-i:ℕ):ℤ)*r.2.2+(i:ℤ)*s.2.2) (b:ℤ)

def chordBlock (r s : Row) : ℤ :=
  ∑ i ∈ range (s.1-r.1), rootUnits (r.1+i-1)*(chordInt r s i)^2

def chordTable : List Row → ℤ
  | r::s::xs => chordBlock r s + chordTable (s::xs)
  | _ => 0

def chordOrdered (H : ℕ) : List Row → Bool
  | [r] => decide (0<r.1 ∧ r.1=H)
  | r::s::xs => decide (0<r.1 ∧ r.1<s.1) && chordOrdered H (s::xs)
  | [] => false

private theorem chord_value {P : Law} (hp : P ∈ SATModel.Field.Box) {r s : Row}
    (hr : r ∈ orbitRows) (hs : s ∈ orbitRows) (ha : 0 < r.1) (hb : r.1 < s.1)
    {i : ℕ} (hi : i < s.1-r.1) :
    moment P (r.1+i) ≤ (chordInt r s i:ℝ)/10^10 := by
  let b := s.1-r.1
  have hb₀ : 0 < b := by omega
  have hStep : r.1 + b = s.1 := by omega
  have hI : (i:ℝ)≤b := by exact_mod_cast hi.le
  have hB : (0:ℝ)<b := by exact_mod_cast hb₀
  have hx := curve_moment_chord P ha hi.le hb₀
  change (b:ℝ)*_≤_ at hx
  rw [hStep] at hx
  have hc := (mul_le_mul_of_nonneg_left (endpoints hp hr).2 (sub_nonneg.mpr hI))
  have he := (mul_le_mul_of_nonneg_left (endpoints hp hs).2 (Nat.cast_nonneg i))
  have hbz : (0:ℤ)<(b:ℤ) := by exact_mod_cast hb₀
  have hn := le_ceil_mul (((b-i:ℕ):ℤ)*r.2.2+(i:ℤ)*s.2.2) hbz
  change (((b-i:ℕ):ℤ)*r.2.2+(i:ℤ)*s.2.2) ≤ (chordInt r s i)*(b:ℤ) at hn
  have hR : (((b-i:ℕ):ℝ)*(r.2.2:ℝ)+(i:ℝ)*(s.2.2:ℝ)) ≤ (chordInt r s i:ℝ)*(b:ℝ) := by exact_mod_cast hn
  rw [Nat.cast_sub hi.le] at hR
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<10^10)]
  apply le_of_mul_le_mul_left (_ : (b:ℝ)*_ ≤ (b:ℝ)*_) hB
  nlinarith only [mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ)≤10^10),hc,he,hR]

private theorem chord_block_sound {P : Law} (hp : P ∈ SATModel.Field.Box) {r s : Row}
    (hr : r ∈ orbitRows) (hs : s ∈ orbitRows) (ha : 0 < r.1) (hb : r.1 < s.1) :
    (∑ i ∈ range (s.1-r.1),termV P (r.1+i)) ≤ (chordBlock r s:ℝ)/10^32 := by
  unfold chordBlock
  push_cast
  rw [sum_div]
  apply sum_le_sum
  intro i hi
  let j := r.1+i-1
  let m := moment P (r.1+i)
  have hM := (moment_mem P (r.1+i)).1
  have hu := chord_value hp hr hs ha hb (mem_range.mp hi)
  have hB := coeff_units j
  have hU : 0 ≤ (chordInt r s i:ℝ)/10^10 := hM.trans hu
  have hh := mul_le_mul (show halfCoeff j ≤ (rootUnits j:ℝ)/10^12 by linarith only [hB])
    (pow_le_pow_left₀ hM hu 2) (sq_nonneg m) (div_nonneg (unit_nonneg j) (by norm_num))
  refine hh.trans_eq ?_
  ring

private theorem chord_table_sound {P : Law} (hp : P ∈ SATModel.Field.Box) {H : ℕ} (r : Row) (xs : List Row)
    (hO : chordOrdered H (r::xs)=true) (hS : ∀ z ∈ r::xs, z ∈ orbitRows) :
    (∑ i ∈ range H,termV P i) ≤ (∑ i ∈ range r.1,termV P i)+(chordTable (r::xs):ℝ)/10^32 := by
  induction xs generalizing r with
  | nil =>
    have hr : r.1=H := ((of_decide_eq_true hO) : 0<r.1 ∧ r.1=H).2
    simp [hr,chordTable]
  | cons s xs ih =>
    have hr : 0<r.1 ∧ r.1<s.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hO).1
    have ht := ih s (Bool.and_eq_true_iff.mp hO).2 (fun z hz => hS z (List.mem_cons_of_mem _ hz))
    have hb := chord_block_sound hp (hS r (by simp)) (hS s (by simp)) hr.1 hr.2
    have hs : r.1+(s.1-r.1)=s.1 := Nat.add_sub_of_le hr.2.le
    rw [← hs,sum_range_add] at ht
    simp only [chordTable,Int.cast_add]
    linarith only [hb,ht]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem scalar_chord_prefix {P : Law} (hp : P ∈ SATModel.Field.Box) :
    (∑ i ∈ range 1592,halfCoeff i/2*(moment P (i+1))^2) ≤ 0.127281261 := by
  have h := chord_table_sound hp (H:=1593) (orbitRows.headD ⟨0,0,0⟩) orbitRows.tail
      (by decide +kernel)
      (fun _ h => h)
  have hnum : chordTable orbitRows ≤ 25456252194624119550177268112143 := by decide +kernel
  have hn : (chordTable orbitRows:ℝ) ≤ 25456252194624119550177268112143 := by exact_mod_cast hnum
  change (∑ j ∈ range (1+1592),termV P j) ≤ (∑ j ∈ range 1,termV P j)+(chordTable orbitRows:ℝ)/10^32 at h
  rw [sum_range_add] at h
  have he : (∑ j ∈ range 1592,halfCoeff j/2*(moment P (j+1))^2) =
      (∑ j ∈ range 1592,termV P (1+j))/2 := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro j _
    unfold termV
    rw [show 1+j-1=j by omega]
    ring
  rw [he]
  norm_num at hn ⊢
  linarith only [h,hn]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar_price_chord {P : Law} (hp : P ∈ SATModel.Field.Box) : priorHalf P ≤ 0.1272821 := by
  let f := fun n => halfCoeff n/2*(moment P (n+1))^2
  apply le_of_tendsto (priorHalf_limit hp.2.1)
  filter_upwards [eventually_ge_atTop 1593] with n hn
  let m := n-1593
  have he : n=(1592+1)+m := by omega
  change (∑ i ∈ range n,f i) ≤ 0.1272821
  rw [he,sum_range_add,sum_range_succ]
  have h₁ := scalar_chord_prefix hp
  have h₂ := scalar_tail hp m
  have hz := (endpoints hp (r:=(1593,521564,559642)) (by decide +kernel)).2
  have hM : moment P 1593 ≤ 0.0000559642 := by norm_num at hz ⊢; linarith only [hz]
  have hU := coeff_units 1592
  have hUn : (rootUnits 1592:ℝ) ≤ 15000000000 := by
    exact_mod_cast (show rootUnits 1592 ≤ 15000000000 by decide +kernel)
  have hb : halfCoeff 1592/2 ≤ 0.0075 := by norm_num at hUn ⊢; linarith only [hU,hUn]
  have hh := mul_le_mul hb (pow_le_pow_left₀ (moment_mem P 1593).1 hM 2)
    (sq_nonneg (moment P 1593)) (by norm_num)
  change f 1592 ≤ 0.0075*(0.0000559642:ℝ)^2 at hh
  linarith only [h₁,h₂,hh]

#print axioms scalar_chord_prefix
#print axioms scalar_price_chord
end Response.SATSign.DotMoment


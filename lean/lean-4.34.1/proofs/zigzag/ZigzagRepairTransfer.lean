module

public import ZigzagSequentialRepair
public import Mathlib.Algebra.Order.Chebyshev
@[expose] public section

/-! A finite second-moment bound transfers a bias through the exact repair
coupling. The quantitative error is the square root of the relative
variance of the fresh weight. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

def finiteMean {I : Type*} [Fintype I] (f : I → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card I

theorem finiteMean_bias {I : Type*} [Fintype I] [Nonempty I]
    (weight test : I → ℝ) (positive : 0 < finiteMean weight)
    (test_nonneg : ∀ i, 0 ≤ test i) (test_le_one : ∀ i, test i ≤ 1) :
    |finiteMean test - finiteMean (fun i => weight i * test i) / finiteMean weight| ≤
      √(finiteMean (fun i => weight i ^ 2) / (finiteMean weight)^2 - 1) := by
  let m := finiteMean weight
  let N := (Fintype.card I:ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hm : m ≠ 0 := positive.ne'
  have hsum : ∑ i, weight i = m*N := (div_eq_iff hn.ne').mp rfl
  let d (i : I) := 1 - weight i/m
  have variance : finiteMean (fun i => d i^2) = finiteMean (fun i => weight i^2) / m^2 - 1 := by
    calc
      _ = finiteMean (fun i => 1-(2/m)*weight i + weight i^2/m^2) := by
        congr 1
        funext i
        dsimp only [d]
        ring
      _ = _ := by
        unfold finiteMean
        rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
          ← sum_div, hsum]
        change (N*1 - (2/m)*(m*N) + (∑ i, weight i^2)/m^2)/N =
          ((∑ i, weight i^2)/N)/m^2-1
        field_simp [hn.ne',hm]
        ring
  have difference : finiteMean test - finiteMean (fun i => weight i * test i)/m =
      finiteMean (fun i => d i * test i) := by
    unfold finiteMean
    calc
      _ = ((∑ i, test i) - (∑ i, (weight i/m)*test i))/N := by
        simp only [div_mul_eq_mul_div, ← sum_div]
        ring
      _ = _ := by simp only [d, N, sub_mul, one_mul, sum_sub_distrib]
  rw [difference, ← variance]
  calc
    |finiteMean (fun i => d i * test i)| ≤ finiteMean (fun i => |d i|) := by
      unfold finiteMean
      rw [abs_div, abs_of_nonneg hn.le]
      apply div_le_div_of_nonneg_right _ hn.le
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (test_nonneg i)]
      exact mul_le_of_le_one_right (abs_nonneg _) (test_le_one i)
    _ ≤ √(finiteMean (fun i => d i^2)) := by
      have h := sum_div_card_sq_le_sum_sq_div_card (s:=(univ : Finset I)) (f:=fun i => |d i|)
      simp only [sq_abs, card_univ] at h
      exact (le_sqrt (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) hn.le)
        (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hn.le)).mpr h

/-- Restricting the joint fresh law to retained terms changes event
probabilities by at most the proportion of first-moment mass discarded. -/
theorem finiteMean_retain {I : Type*} [Fintype I] (full retained test : I → ℝ)
    (nn : ∀ i, 0 ≤ retained i) (sub : ∀ i, retained i ≤ full i) (hret : 0 < finiteMean retained)
    (ht : ∀ i, 0 ≤ test i) (ht' : ∀ i, test i ≤ 1) :
    |finiteMean (fun i => retained i * test i) / finiteMean retained -
       finiteMean (fun i => full i * test i) / finiteMean full| ≤
      1 - finiteMean retained / finiteMean full := by
  let r := finiteMean retained
  let f := finiteMean full
  let a := finiteMean (fun i => retained i * test i)
  let z := finiteMean (fun i => full i * test i)
  have compare {x y : I → ℝ} (h : ∀ i, x i ≤ y i) : finiteMean x ≤ finiteMean y :=
    div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)
  have rf : r ≤ f := compare sub
  have hr : r ≠ 0 := hret.ne'
  have hf : 0 < f := hret.trans_le rf
  have nn_a : 0 ≤ a := div_nonneg (sum_nonneg fun i _ => mul_nonneg (nn i) (ht i)) (by positivity)
  have ar : a ≤ r := compare fun i => mul_le_of_le_one_right (nn i) (ht' i)
  have za : a ≤ z := compare fun i => mul_le_mul_of_nonneg_right (sub i) (ht i)
  have loss : z-a ≤ f-r := by
    change (∑ i, full i * test i)/_ - (∑ i, retained i * test i)/_ ≤
      (∑ i, full i)/_ - (∑ i, retained i)/_
    simp only [← sub_div, ← sum_sub_distrib, ← sub_mul]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
      mul_le_of_le_one_right (sub_nonneg.mpr (sub i)) (ht' i)) (by positivity)
  change |a/r - z/f| ≤ 1-r/f
  rw [abs_le]
  constructor
  · have a_le : a/f ≤ a/r := div_le_div_of_nonneg_left nn_a hret rf
    have diff : z/f - a/f ≤ 1-r/f := by
      rw [← sub_div, ← div_self hf.ne', ← sub_div]
      exact div_le_div_of_nonneg_right loss hf.le
    linarith
  · have bound : a/r - a/f ≤ 1-r/f := by
      rw [show a/r - a/f = (a/r)*(1-r/f) by field_simp [hr,hf.ne']]
      exact mul_le_of_le_one_left (sub_nonneg.mpr ((div_le_one hf).mpr rf))
        ((div_le_one hret).mpr ar)
    have a_le : a/f ≤ z/f := div_le_div_of_nonneg_right za hf.le
    linarith

variable {n b : ℕ}

abbrev FreeBits (Y : Finset (Label n b)) :=
  Fin (ER.pairs n \ Zigzag.holes Y).toList.length → Bool

def repairEvent (Y : Finset (Label n b)) (event : Graph n → Prop) (bits : FreeBits Y) : ℝ :=
  let todo := (ER.pairs n \ Zigzag.holes Y).toList
  (∑ G, if event G then jointMass Y todo ∅ (Zigzag.holes Y) bits G else 0) / (1/2:ℝ)^todo.length

theorem repairEvent_mean (Y : Finset (Label n b)) (event : Graph n → Prop) :
    finiteMean (repairEvent Y event) = (((fibre Y).filter event).card:ℝ) / (fibre Y).card := by
  let todo := (ER.pairs n \ Zigzag.holes Y).toList
  let μ := jointMass Y todo ∅ (Zigzag.holes Y)
  have total : (Fintype.card (FreeBits Y):ℝ) = 2^todo.length := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  change ((∑ bits : FreeBits Y, (∑ G, if event G then μ bits G else 0) / (1/2:ℝ)^todo.length) /
    (Fintype.card (FreeBits Y):ℝ)) = _
  rw [← sum_div, div_div, total, div_pow, one_pow, div_mul_cancel₀ _ (by positivity), div_one]
  simp_rw [← sum_filter]
  rw [sum_comm]
  calc
    _ = ∑ G ∈ (univ : Finset (Graph n)).filter event,
        if G ∈ fibre Y then 1 / ((fibre Y).card:ℝ) else 0 := by
      refine sum_congr rfl fun G _ => ?_
      simpa only [initial_completions] using jointMass_actual Y todo ∅ (Zigzag.holes Y) G
    _ = _ := by
      have same : ((univ : Finset (Graph n)).filter event).filter (fun G => G ∈ fibre Y) =
          (fibre Y).filter event := by
        ext G
        simp only [mem_filter, mem_univ, true_and, and_comm]
      rw [← sum_filter, same, sum_const, nsmul_eq_mul, mul_one_div]

theorem repairEvent_bias (Y : Finset (Label n b)) (h : (fibre Y).Nonempty)
    (event : Graph n → Prop) (weight : FreeBits Y → ℝ) (positive : 0 < finiteMean weight) :
    |(((fibre Y).filter event).card:ℝ)/(fibre Y).card -
       finiteMean (fun bits => weight bits * repairEvent Y event bits)/finiteMean weight| ≤
      √(finiteMean (fun bits => weight bits^2)/(finiteMean weight)^2 - 1) := by
  rw [← repairEvent_mean]
  refine finiteMean_bias weight _ positive (fun bits => ?_) (fun bits => ?_)
  · unfold repairEvent
    refine div_nonneg (sum_nonneg fun G _ => ?_) (by positivity)
    split
    · exact (reconstruct Y h).1 bits G
    · exact le_rfl
  · unfold repairEvent
    apply (div_le_one (by positivity)).mpr
    rw [← (reconstruct Y h).2.1 bits]
    apply sum_le_sum
    intro G _
    split
    · exact le_rfl
    · exact (reconstruct Y h).1 bits G

end Response.Zigzag.Replica.FibreRepair

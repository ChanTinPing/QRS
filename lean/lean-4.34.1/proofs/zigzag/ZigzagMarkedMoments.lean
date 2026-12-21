module

public import ZigzagTagWeight
public import ZigzagRepairTransfer
@[expose] public section

/-! Products of marked proper terms combine their forced edges, fields,
and private-tag exponents exactly. A kept-pair restriction may be used
before passing to the signed-field envelope. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n : ℕ} {I : Type*} [Fintype I]

structure MarkedTerm (n : ℕ) (I : Type*) where
  forced : ER.Edges n
  field : Fin n × Fin n → ℝ
  tag : I → ℝ
  center : ℝ

def MarkedTerm.weight (t : MarkedTerm n I) (E : I → ER.Edges n) (G : Graph n) : ℝ :=
  exp t.center * (fieldTerm t.forced t.field G * tagPenalty univ E t.tag G)

def MarkedTerm.pair (s t : MarkedTerm n I) : MarkedTerm n I where
  forced := s.forced ∪ t.forced
  field e := s.field e + t.field e
  tag i := s.tag i + t.tag i
  center := s.center + t.center

theorem MarkedTerm.weight_nonneg (t : MarkedTerm n I) (E : I → ER.Edges n) (G : Graph n) :
    0 ≤ t.weight E G := by
  unfold MarkedTerm.weight fieldTerm Zigzag.miss tagPenalty
  split <;> positivity

theorem MarkedTerm.weight_mul (s t : MarkedTerm n I) (E : I → ER.Edges n) (G : Graph n) :
    s.weight E G*t.weight E G = (s.pair t).weight E G := by
  unfold MarkedTerm.weight MarkedTerm.pair
  have h : tagPenalty univ E (fun i => s.tag i+t.tag i) G =
      tagPenalty univ E s.tag G * tagPenalty univ E t.tag G := by
    simp only [tagPenalty,add_mul,sum_add_distrib,neg_add,exp_add]
  rw [h,exp_add,← fieldTerm_mul]
  ring

def MarkedTerm.envelope (t : MarkedTerm n I) (E : I → ER.Edges n) (G : Graph n) : ℝ :=
  exp (t.center-∑ i ∈ forcedTags t.forced univ E, t.tag i) *
    (fieldTerm t.forced t.field G * tagPenalty (genericTags t.forced univ E) E t.tag G)

theorem MarkedTerm.weight_le_envelope (t : MarkedTerm n I) (E : I → ER.Edges n)
    (nn : ∀ i, 0 ≤ t.tag i) (G : Graph n) : t.weight E G ≤ t.envelope E G := by
  rw [MarkedTerm.envelope,sub_eq_add_neg,exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (tagged_field_envelope t.forced t.field univ E t.tag nn G) (exp_pos _).le

variable {J : Type*} [Fintype J]

def markedCount (t : J → MarkedTerm n I) (E : I → ER.Edges n)
    (keep : J → Graph n → Prop) (G : Graph n) : ℝ :=
  ∑ j, if keep j G then (t j).weight E G else 0

theorem markedCount_second_le (t : J → MarkedTerm n I) (E : I → ER.Edges n)
    (keep : J → Graph n → Prop) (allowed : J → J → Prop)
    (hh : ∀ j k G, keep j G → keep k G → allowed j k) (nn : ∀ j i, 0 ≤ (t j).tag i) :
    finiteMean (fun G => markedCount t E keep G ^ 2) ≤
      ∑ j, ∑ k, if allowed j k then finiteMean (((t j).pair (t k)).envelope E) else 0 := by
  let f (j : J) (G : Graph n) := if keep j G then (t j).weight E G else 0
  have point (j k : J) (G : Graph n) : f j G*f k G ≤
      if allowed j k then ((t j).pair (t k)).envelope E G else 0 := by
    by_cases h : keep j G ∧ keep k G
    · rw [ite_eq_left (hh j k G h.1 h.2)]
      simp only [f,ite_eq_left h.1,ite_eq_left h.2,MarkedTerm.weight_mul]
      exact MarkedTerm.weight_le_envelope _ E (fun i => add_nonneg (nn j i) (nn k i)) G
    · have value : f j G*f k G = 0 := by
        unfold f
        by_cases hj : keep j G
        · rw [ite_eq_right (fun hk => h ⟨hj,hk⟩),mul_zero]
        · rw [ite_eq_right hj,zero_mul]
      rw [value]
      split
      · exact (((t j).pair (t k)).weight_nonneg E G).trans
          (MarkedTerm.weight_le_envelope _ E (fun i => add_nonneg (nn j i) (nn k i)) G)
      · exact le_rfl
  have finite (j k : J) : finiteMean (fun G => f j G*f k G) ≤
      if allowed j k then finiteMean (((t j).pair (t k)).envelope E) else 0 := by
    unfold finiteMean
    split_ifs with h
    · exact div_le_div_of_nonneg_right (sum_le_sum fun G _ => by simpa only [ite_eq_left h] using point j k G)
        (by positivity)
    · exact div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun G _ => by simpa only [ite_eq_right h] using point j k G)
        (by positivity)
  calc
    _ = ∑ j, ∑ k, finiteMean (fun G => f j G*f k G) := by
      unfold finiteMean markedCount
      simp only [sq]
      simp_rw [← sum_div, sum_mul, mul_sum]
      congr 1
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_comm
    _ ≤ _ := sum_le_sum fun j _ => sum_le_sum fun k _ => finite j k

private theorem finiteMean_sq_le {K : Type*} [Fintype K] (f : K → ℝ) :
    (finiteMean f)^2 ≤ finiteMean (fun x => f x^2) := by
  simpa only [finiteMean,card_univ] using
    (sum_div_card_sq_le_sum_sq_div_card (s:=(univ : Finset K)) (f:=f))

/-- A first-moment asymptotic and an upper bound for the full kept-pair
envelope give the relative second moment. The pair restriction may
include all deterministic consequences of the one-sided witnesses. -/
theorem markedCount_relativeSecond_tendsto {u : ℕ → ℕ} {I J : ℕ → Type*}
    [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    (t : ∀ i, J i → MarkedTerm (u i) (I i)) (E : ∀ i, I i → ER.Edges (u i))
    (keep : ∀ i, J i → Graph (u i) → Prop) (allowed : ∀ i, J i → J i → Prop)
    (m : ℕ → ℝ)
    (hh : ∀ᶠ i in atTop, ∀ j k G, keep i j G → keep i k G → allowed i j k)
    (nn : ∀ᶠ i in atTop, ∀ j a, 0 ≤ (t i j).tag a)
    (first : Tendsto (fun i => finiteMean (markedCount (t i) (E i) (keep i)) / m i) atTop (𝓝 1))
    (pairs : ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
      (∑ j, ∑ k, if allowed i j k then
        finiteMean (((t i j).pair (t i k)).envelope (E i)) else 0)/(m i)^2 ≤ 1+ε) :
    Tendsto (fun i => finiteMean (fun G => markedCount (t i) (E i) (keep i) G ^ 2) / (m i)^2)
      atTop (𝓝 1) := by
  have hl := first.pow 2
  rw [one_pow] at hl
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · filter_upwards [hl.eventually (lt_mem_nhds ha)] with i h
    refine h.trans_le ?_
    rw [div_pow]
    exact div_le_div_of_nonneg_right (finiteMean_sq_le _) (sq_nonneg _)
  · let ε := (a-1)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hε' : 1+ε < a := by dsimp [ε]; linarith
    filter_upwards [pairs ε hε,hh,nn] with i hi hok hnn
    exact ((div_le_div_of_nonneg_right (markedCount_second_le _ _ _ _ hok hnn) (sq_nonneg _)).trans hi).trans_lt hε'

end Response.Zigzag.Replica.FibreRepair

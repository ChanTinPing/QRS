module

public import BookPrivateCavitySameMReservoirPhysicalSites
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
open Classical
variable {K : Type*} [Fintype K] [DecidableEq K]

theorem mask_card_exp_mgf (q a : ℝ) (T : Finset K) :
    (∑ b : K→Bool, maskWeight q b * Real.exp (a*(maskCard T b:ℝ))) =
      (1+q*(Real.exp a-1))^T.card := by
  have he (b : K→Bool) : Real.exp (a*(maskCard T b:ℝ)) =
      ∏ x : K, if x∈T ∧ b x=true then Real.exp a else 1 := by
    rw [← Finset.prod_filter]
    have heq : (Finset.univ.filter (fun x : K => x∈T ∧ b x=true)) = T.filter (fun x => b x=true) := by ext x; simp
    rw [heq,Finset.prod_const,← Real.exp_natCast_mul]
    congr 1
    exact mul_comm _ _
  simp_rw [maskWeight,he,←Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (x : K) (b : Bool) => (if b=true then q else 1-q) *
    (if x∈T ∧ b=true then Real.exp a else 1))]
  have h (x : K) : (∑ b : Bool, (if b=true then q else 1-q) *
      (if x∈T ∧ b=true then Real.exp a else 1)) =
      if x∈T then 1+q*(Real.exp a-1) else 1 := by
    by_cases hx : x∈T <;> simp [hx,Fintype.univ_bool]
    ring
  simp only [h,←Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const]

theorem mask_centered_mgf (q a : ℝ) (T : Finset K) (hq : 0≤q) (hq₁ : q≤1) (ha : |a|≤1) :
    let μ := q*(T.card:ℝ)
    (∑ b : K→Bool, maskWeight q b * Real.exp (a*((maskCard T b:ℝ)-μ))) ≤ Real.exp (μ*a^2) := by
  dsimp only
  let μ := q*(T.card:ℝ)
  have hqexp (b : K→Bool) : Real.exp (a*((maskCard T b:ℝ)-μ)) =
      Real.exp (-(a*μ))*Real.exp (a*(maskCard T b:ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hR := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ha)).2
  have h : 1+q*(Real.exp a-1) ≤ Real.exp (q*(a+a^2)) := by
    have h' := mul_le_mul_of_nonneg_left (show Real.exp a-1≤a+a^2 by linarith) hq
    linarith [Real.add_one_le_exp (q*(a+a^2))]
  have hPos : 0≤1+q*(Real.exp a-1) := by nlinarith [mul_nonneg hq (Real.exp_pos a).le]
  change _ ≤ Real.exp (μ*a^2)
  have heW (b : K→Bool) : maskWeight q b * Real.exp (a*((maskCard T b:ℝ)-μ)) =
      Real.exp (-(a*μ))*(maskWeight q b*Real.exp (a*(maskCard T b:ℝ))) := by rw [hqexp]; ring
  change (∑ b : K→Bool, maskWeight q b * Real.exp (a*((maskCard T b:ℝ)-μ))) ≤ _
  simp_rw [heW]
  rw [← Finset.mul_sum,mask_card_exp_mgf]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPos h _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_natCast_mul,← Real.exp_add]
  congr 1
  dsimp [μ]
  ring

theorem mask_one_side_tail (q a u : ℝ) (T : Finset K) (hq : 0≤q) (hq₁ : q≤1) (ha : |a|≤1) :
    let μ := q*(T.card:ℝ)
    (∑ b : K→Bool, if u < a*((maskCard T b:ℝ)-μ) then maskWeight q b else 0) ≤
      Real.exp (μ*a^2-u) := by
  dsimp only
  let μ := q*(T.card:ℝ)
  calc
    _ ≤ ∑ b : K→Bool, Real.exp (-u)*(maskWeight q b *
        Real.exp (a*((maskCard T b:ℝ)-μ))) := by
      refine Finset.sum_le_sum fun b _ => ?_
      have hw := maskWeight_nonneg q hq hq₁ b
      change (if u<a*((maskCard T b:ℝ)-μ) then maskWeight q b else 0)≤_
      split
      · rename_i hu
        have hh := Real.one_le_exp (show 0≤ -u+a*((maskCard T b:ℝ)-μ) by linarith)
        rw [Real.exp_add] at hh
        simpa only [mul_one,mul_left_comm] using mul_le_mul_of_nonneg_left hh hw
      · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hw (Real.exp_pos _).le)
    _ ≤ Real.exp (-u)*Real.exp (μ*a^2) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mask_centered_mgf q a T hq hq₁ ha) (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

theorem mask_size_relative_tail (q ε : ℝ) (T : Finset K) (hq : 0≤q) (hq₁ : q≤1)
    (hε : 0<ε) (hε₁ : ε≤2) :
    let μ := q*(T.card:ℝ)
    (∑ b : K→Bool, if ε*μ < |(maskCard T b:ℝ)-μ| then maskWeight q b else 0)≤
      2*Real.exp (-μ*ε^2/4) := by
  dsimp only
  let μ := q*(T.card:ℝ)
  let a := ε/2
  let u := a*ε*μ
  have ha : 0<a := by dsimp [a]; positivity
  have hab : |a|≤1 := by rw [abs_of_pos ha]; dsimp [a]; linarith
  have hn : |-a|≤1 := by rw [abs_neg]; exact hab
  have he₁ := mask_one_side_tail q a u T hq hq₁ hab
  have he₂ := mask_one_side_tail q (-a) u T hq hq₁ hn
  calc
    _ ≤ ∑ b : K→Bool,
      ((if u<a*((maskCard T b:ℝ)-μ) then maskWeight q b else 0)+
       (if u< -a*((maskCard T b:ℝ)-μ) then maskWeight q b else 0)) := by
      refine Finset.sum_le_sum fun b _ => ?_
      change (if ε*μ < |(maskCard T b:ℝ)-μ| then maskWeight q b else 0)≤_
      have hw := maskWeight_nonneg q hq hq₁ b
      split
      · rename_i hh
        rcases lt_abs.mp hh with hg|hg
        · have h1 : u<a*((maskCard T b:ℝ)-μ) := by dsimp [u]; rw [mul_assoc]; exact mul_lt_mul_of_pos_left hg ha
          rw [ite_eq_left h1]
          exact le_add_of_nonneg_right (by split <;> first | exact hw | rfl)
        · have hn' : ε*μ < -((maskCard T b:ℝ)-μ) := by linarith
          have h2 : u< -a*((maskCard T b:ℝ)-μ) := by
            have hh := mul_lt_mul_of_pos_left hn' ha
            dsimp [u]
            nlinarith
          rw [ite_eq_left h2]
          exact le_add_of_nonneg_left (by split <;> first | exact hw | rfl)
      · apply add_nonneg <;> split <;> first | exact hw | rfl
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      refine (add_le_add he₁ he₂).trans_eq ?_
      rw [neg_sq]
      have he : μ*a^2-u= -μ*ε^2/4 := by dsimp [a,u]; ring
      rw [he]
      ring

end JSP960.BookPrivateCavity.SameM.Reservoir


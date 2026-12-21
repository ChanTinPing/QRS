module

public import ZigzagMarkProductMoments
public import ZigzagMarkOccupancy
@[expose] public section

/-! The residual quadratic term from the fully forced top tags. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {x b : ℕ}

def markSide (r : ℝ) (side : Bool) (a : Bool × Bool) : ℝ :=
  vertexMark r (if side then a.1 else a.2)

theorem markSide_abs_le {r : ℝ} (hr : 1 ≤ r) (side : Bool) (a : Bool × Bool) :
    |markSide r side a| ≤ r := by
  have pos : 0 < r := zero_lt_one.trans_le hr
  unfold markSide
  generalize (if side then a.1 else a.2) = u
  cases u
  · simp only [vertexMark,Bool.false_eq_true,ite_false,abs_neg,abs_of_nonneg (inv_nonneg.mpr pos.le)]
    exact (inv_le_one_of_one_le₀ hr).trans hr
  · simp only [vertexMark,ite_true,abs_of_nonneg pos.le,le_refl]

theorem markSide_centered {r : ℝ} (hr : 0 < r) (side : Bool) :
    markMean (pairMarkMass r) (markSide r side) = 0 := by
  have h : 1+r^2 ≠ 0 := by positivity
  cases side <;> simp only [markMean,Fintype.sum_prod_type,Fintype.sum_bool,pairMarkMass,vertexMarkMass,
    markSide,vertexMark,ite_true,ite_false,Bool.false_eq_true] <;> field_simp [hr.ne',h] <;> ring

theorem markSide_variance {r : ℝ} (hr : 0 < r) (side : Bool) :
    markMean (pairMarkMass r) (fun a => (markSide r side a)^2) = 1 := by
  have h : 1+r^2 ≠ 0 := by positivity
  cases side <;> simp only [markMean,Fintype.sum_prod_type,Fintype.sum_bool,pairMarkMass,vertexMarkMass,
    markSide,vertexMark,ite_true,ite_false,Bool.false_eq_true] <;> field_simp [hr.ne',h] <;> ring

def forcedQuadratic (A : Finset (Finset (Fin x))) (r β : ℝ) (bits : Fin x → Bool × Bool) : ℝ :=
  -β^2/2 * ∑ U ∈ A, ((1+∑ v ∈ U, markSide r true (bits v))^2+(1+∑ v ∈ U, markSide r false (bits v))^2)

theorem forcedQuadratic_mean (A : Finset (Finset (Fin x))) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (size : ∀ U ∈ A, U.card = b) :
    markMean (markProductMass (fun _ : Fin x => pairMarkMass r)) (forcedQuadratic A r β) =
      -β^2*(A.card:ℝ)*((b:ℝ)+1) := by
  have h (U : Finset (Fin x)) (side : Bool) :
      markMean (markProductMass (fun v : Fin x => pairMarkMass r))
        (fun a => (1+∑ v ∈ U, markSide r side (a v))^2) = 1+U.card := by
    convert markProduct_affine_square_mean (fun _ => pairMarkMass r) (fun _ => markSide r side)
      (fun _ => pairMarkMass_total r) (fun _ => markSide_centered hr side) (fun _ => markSide_variance hr side) U
      using 1
    exact markMean_fintype_irrel _ _ _ _
  unfold markMean forcedQuadratic
  simp_rw [mul_left_comm (markProductMass _ _) (-β^2/2)]
  rw [← mul_sum,show -β^2*(A.card:ℝ)*(b+1) = (-β^2/2)*((A.card:ℝ)*(2*(b+1))) by ring]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm (s:=univ) (t:=A)]
  have hh (U : Finset (Fin x)) (hs : U ∈ A) :
      (∑ a : Fin x → Bool × Bool, markProductMass (fun _ => pairMarkMass r) a*
        ((1+∑ v ∈ U, markSide r true (a v))^2+(1+∑ v ∈ U, markSide r false (a v))^2)) = 2*((b:ℝ)+1) := by
    simp only [mul_add,sum_add_distrib]
    change markMean (markProductMass (fun _ => pairMarkMass r)) (fun a => (1+∑ v ∈ U, markSide r true (a v))^2)+
      markMean (markProductMass (fun _ => pairMarkMass r)) (fun a => (1+∑ v ∈ U, markSide r false (a v))^2) = _
    rw [h U true,h U false,size U hs]
    ring
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]

set_option maxHeartbeats 600000 in
theorem forcedQuadratic_variation (A : Finset (Finset (Fin x))) {r : ℝ} (hr : 1 ≤ r) (β : ℝ)
    (size : ∀ U ∈ A, U.card = b) (cap : ∀ v, vertexOccupancy A v ≤ 2) (i : Fin x)
    (a c : Fin x → Bool × Bool) (same : ∀ j, j ≠ i → a j = c j) :
    |forcedQuadratic A r β a-forcedQuadratic A r β c| ≤ 8*β^2*r*(1+b*r) := by
  let R := (1:ℝ)+b*r
  let two (U : Finset (Fin x)) (p : Fin x → Bool × Bool) :=
    (1+∑ v ∈ U, markSide r true (p v))^2+(1+∑ v ∈ U, markSide r false (p v))^2
  let A' := A.filter (fun U => i ∈ U)
  have rn : 0 ≤ r := zero_le_one.trans hr
  have Rn : 0 ≤ R := by unfold R; positivity
  have row (U : Finset (Fin x)) (hu : U ∈ A) (p : Fin x → Bool × Bool) (side : Bool) :
      |1+∑ v ∈ U, markSide r side (p v)| ≤ R := by
    refine (abs_add_le ..).trans ?_
    rw [abs_one]
    refine add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => r) fun v _ =>
      markSide_abs_le hr side (p v)).trans_eq ?_))
    rw [sum_const,nsmul_eq_mul,size U hu]
  have diff (U : Finset (Fin x)) (hi : i ∈ U) (side : Bool) :
      |(1+∑ v ∈ U, markSide r side (a v))-(1+∑ v ∈ U, markSide r side (c v))| ≤ 2*r := by
    rw [add_sub_add_left_eq_sub,← sum_erase_add _ _ hi,← sum_erase_add _ _ hi]
    have e : (∑ v ∈ U.erase i, markSide r side (a v)) = ∑ v ∈ U.erase i, markSide r side (c v) :=
      sum_congr rfl fun j hj => by rw [same j (mem_erase.mp hj).1]
    rw [e,add_sub_add_left_eq_sub]
    refine (abs_sub_le _ 0 _).trans ?_
    simp only [sub_zero,zero_sub,abs_neg,two_mul]
    exact add_le_add (markSide_abs_le hr side _) (markSide_abs_le hr side _)
  have zero (U : Finset (Fin x)) (hi : i ∉ U) : two U a-two U c = 0 := by
    have z (side : Bool) : (∑ v ∈ U, markSide r side (a v)) = ∑ v ∈ U, markSide r side (c v) :=
      sum_congr rfl fun v hv => by rw [same v (fun he => hi (he ▸ hv))]
    unfold two
    rw [z true,z false,sub_self]
  have active (U : Finset (Fin x)) (hu : U ∈ A') : |two U a-two U c| ≤ 8*r*R := by
    obtain ⟨hu,hi⟩ := mem_filter.mp hu
    have bound (side : Bool) :
        |(1+∑ v ∈ U, markSide r side (a v))^2-(1+∑ v ∈ U, markSide r side (c v))^2| ≤ 4*r*R := by
      rw [sq_sub_sq,abs_mul]
      have H : |(1+∑ v ∈ U, markSide r side (a v))+(1+∑ v ∈ U, markSide r side (c v))| ≤ 2*R :=
        (abs_add_le ..).trans ((add_le_add (row U hu a side) (row U hu c side)).trans_eq (by ring))
      calc
        _ ≤ (2*R)*(2*r) := mul_le_mul H (diff U hi side) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    unfold two
    rw [add_sub_add_comm]
    exact (abs_add_le ..).trans ((add_le_add (bound true) (bound false)).trans_eq (by ring))
  change |(-β^2/2)*(∑ U ∈ A, two U a)-(-β^2/2)*(∑ U ∈ A, two U c)| ≤ _
  rw [← mul_sub,← sum_sub_distrib,abs_mul,abs_div,abs_neg,abs_of_nonneg (sq_nonneg β),
    abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  have restrict : (∑ U ∈ A, (two U a-two U c)) = ∑ U ∈ A', (two U a-two U c) := by
    unfold A'
    rw [sum_filter]
    refine sum_congr rfl fun U _ => ?_
    by_cases h : i ∈ U <;> simp [h,zero U]
  rw [restrict]
  have s : |∑ U ∈ A', (two U a-two U c)| ≤ 16*r*R := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum active).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cap i)) (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left s (by positivity)).trans_eq (by unfold R; ring)

end Response.Zigzag.Replica.FibreRepair

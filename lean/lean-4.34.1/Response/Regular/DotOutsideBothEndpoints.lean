module

public import Response.Regular.DotOutsideRealEndpoint
public import Response.Regular.DotOutsideUnaryEndpoint
public import Response.Regular.DotOutsideTiltTail
@[expose] public section

/-! Explicit finite bridge from the physical schedule to full-pairing
colourability. This divides by the exact retained dummy-count price. -/

open Finset Real Response.ER
noncomputable section
namespace Response.Regular.DotOuter

theorem fullPrice_pos (N T : ℕ) {b : ℝ} (hb : 0 < b) : 0 < fullPrice N T b := by
  unfold fullPrice
  apply sum_pos'
  · intro i _
    unfold binWeight
    positivity
  · refine ⟨0,by simp,?_⟩
    unfold binWeight
    norm_num
    positivity

theorem fullPrice_lower (N T : ℕ) {b t : ℝ} (hb : 0 < b) (hB : b ≤ 1) (ht : 0 ≤ t) :
    ((1+b)/2)^T *
      (1-exp ((T:ℝ)*(2*(1/(1+b))-1)+(T:ℝ)*t^2/2-t*((N:ℝ)-T))) ≤ fullPrice N T b := by
  let p : ℝ := 1/(1+b)
  have nz : 0 < 1+b := by positivity
  have pI : p ∈ Set.Icc (1/2:ℝ) 1 := by
    refine ⟨?_,?_⟩
    · exact (le_div_iff₀ nz).mpr (by linarith)
    · exact (div_le_iff₀ nz).mpr (by linarith)
  rw [real_endpoint_price N T hb]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by positivity) _)
  change 1-exp ((T:ℝ)*(2*p-1)+(T:ℝ)*t^2/2-t*((N:ℝ)-T)) ≤
    ∑ j ∈ (range (T+1)).filter (fun j=>2*j≤N), binWeight p T j
  have total :
      (∑ j ∈ (range (T+1)).filter (fun j=>2*j≤N), binWeight p T j) +
        (∑ j ∈ (range (T+1)).filter (fun j=>¬2*j≤N), binWeight p T j) = 1 := by
    rw [sum_filter,sum_filter,←sum_add_distrib,←binWeight_total T p]
    exact sum_congr rfl fun j _ => by by_cases hj : 2*j ≤ N <;> simp [hj]
  have tail :
      (∑ j ∈ (range (T+1)).filter (fun j=>¬2*j≤N), binWeight p T j) ≤
      exp ((T:ℝ)*(2*p-1)+(T:ℝ)*t^2/2-t*((N:ℝ)-T)) := by
    refine (sum_le_sum_of_subset_of_nonneg (t:=(range (T+1)).filter
      (fun j : ℕ => (N:ℝ)-T ≤ 2*(j:ℝ)-T)) ?_ ?_).trans
      (tilted_tail T pI ht)
    · intro j hj
      obtain ⟨mem,gt⟩ := mem_filter.mp hj
      have hr : (N:ℝ) < 2*(j:ℝ) := by exact_mod_cast (Nat.lt_of_not_ge gt)
      exact mem_filter.mpr ⟨mem,by linarith⟩
    · have h1 := pI.2
      have h0 : 0 ≤ p := by linarith [pI.1]
      intro j _ _
      unfold binWeight
      positivity
  linarith

variable {N k : ℕ} {V : Type} [DecidableEq V] [Fintype V]

theorem finite_full_pair_colour_bound (hk : 2 ≤ k) (a : UnitInterval) (ha : 0 < a.val)
    (p : Fin N → V) (onto : Function.Surjective p) (d m T r : ℕ) (hT : T ≤ N) (hR : 2 ≤ r)
    (counts : ∀ v : V, ((univ : Finset (Fin N)).toList.map p).count v = d)
    {t : ℝ} (ht : 0 ≤ t) :
    probabilityPay hk a (liftEnsemble p onto (initial univ)) m (N/2) 0 ≤
      ((1 + 1 / (2*a.val^(alpha m)*((r:ℝ)-1)))^T *
       ((Response.Regular.Z ((1-a.val)/k) k d)^((Fintype.card V:ℝ)*(alpha m)) /
          (a.val^(alpha m))^(N-T) +
        (T:ℝ)*exp ((T:ℝ)*t^2/2-t*((N:ℝ)-r-T+1)))) /
        fullPrice N T ((Response.ER.q k a.val a.val)^(alpha m)) := by
  let E := liftEnsemble p onto (initial (univ : Solutions V k))
  let b := (Response.ER.q k a.val a.val)^(alpha m)
  have bpos : 0 < b := rpow_pos_of_pos (q_pos hk a a) _
  have positive : 0 < fullPrice N T b := fullPrice_pos N T bpos
  apply (le_div_iff₀ positive).mpr
  have lower := mixPay_real_endpoint hk a E m T
  have transfer := mixPay_schedule_bound hk a ha E m T r hR ht
  have upper := mixPay_unary_endpoint hk a ha p onto d m T hT counts
  have rR : (2:ℝ) ≤ r := by exact_mod_cast hR
  have nonneg : 0 ≤ (1+1/(2*a.val^(alpha m)*((r:ℝ)-1)))^T := by
    apply pow_nonneg
    exact le_trans zero_le_one (le_add_of_nonneg_right
      (one_div_nonneg.mpr (mul_nonneg (by positivity) (by linarith))))
  exact lower.trans (transfer.trans (mul_le_mul_of_nonneg_left (add_le_add upper le_rfl) nonneg))

#print axioms fullPrice_lower
#print axioms finite_full_pair_colour_bound
end Response.Regular.DotOuter

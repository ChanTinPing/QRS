module

public import Response.ERLower.LetterSensitivity
@[expose] public section

/-! The second moment of the missing count for arbitrary posterior
letters, not only the scalar symmetric prior. -/
open Finset Real Response.ER
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {k : ℕ}

theorem E_scale (ps : List (Letter k)) (c : ℝ) (f : State k → ℝ) :
    E ps (fun s => c*f s) = c*E ps f := by simpa using Channel.linear ps c 0 f f

theorem hit_append (p : Letter k) (ps : List (Letter k)) (a : Fin k) :
    Channel.A (p::ps) a = (1-p.p a)*Channel.A ps a := by
  have h (s : State k) :
      Channel.step p (absHit a) s = (1-p.p a)*absHit a s := by
    by_cases ha : a ∈ s
    · unfold Channel.step
      simp only [absHit,ite_eq_left ha,mem_erase]
      have eq' (b : Fin k) : p.p b * (if a≠b ∧ a ∈ s then (1:ℝ) else 0) =
        p.p b-(if b=a then p.p b else 0) := by
          by_cases hab : b=a
          · subst b; simp
          · simp [hab,Ne.symm hab,ha]
      simp_rw [eq',sum_sub_distrib]
      simp
    · have e (b : Fin k) : absHit a (s.erase b)=0 := by simp [absHit,mem_erase,ha]
      simp [Channel.step,absHit,ha,mem_erase]
  change E ps (Channel.step p (absHit a)) = (1-p.p a)*E ps (absHit a)
  rw [funext h]
  exact E_scale ps _ _

theorem both_append (p : Letter k) (ps : List (Letter k)) {a b : Fin k} (hab : a≠b) :
    Both (p::ps) a b = (1-p.p a-p.p b)*Both ps a b := by
  have h (s : State k) :
      Channel.step p (doubleHit a b) s = (1-p.p a-p.p b)*doubleHit a b s := by
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
    · have e (c : Fin k) : p.p c * doubleHit a b (s.erase c) =
          p.p c-(if c=a then p.p c else 0)-(if c=b then p.p c else 0) := by
        by_cases h₁ : c=a
        · subst c; simp [doubleHit,hab,ha,hb]
        · by_cases h₂ : c=b
          · subst c; simp [doubleHit,Ne.symm hab,ha,hb]
          · simp [doubleHit,ha,hb,h₁,h₂,Ne.symm h₁,Ne.symm h₂,mem_erase]
      unfold Channel.step
      simp_rw [e,sum_sub_distrib]
      simp [doubleHit,ha,hb]
      ring
    · simp [Channel.step,doubleHit,mem_erase,hb]
    · simp [Channel.step,doubleHit,mem_erase,ha]
    · simp [Channel.step,doubleHit,mem_erase,ha]
  change E ps (Channel.step p (doubleHit a b)) = (1-p.p a-p.p b)*E ps (doubleHit a b)
  rw [funext h]
  exact E_scale ps _ _

theorem hit_nn (ps : List (Letter k)) (a : Fin k) : 0 ≤ Channel.A ps a :=
  Channel.nn ps (by intro s; split <;> norm_num)

theorem both_nn (ps : List (Letter k)) (a b : Fin k) : 0 ≤ Both ps a b :=
  Channel.nn ps (by intro s; unfold doubleHit; split <;> norm_num)

theorem two_product_bound (ps : List (Letter k)) {a b : Fin k} (hab : a≠b) :
    Both ps a b ≤ Channel.A ps a * Channel.A ps b := by
  induction ps with
  | nil => simp [Both,Channel.A,E,doubleHit]
  | cons p ps ih =>
    rw [both_append p ps hab,hit_append,hit_append]
    rw [mul_mul_mul_comm]
    refine mul_le_mul ?_ ih (both_nn ps a b) (mul_nonneg (sub_nonneg.mpr (p.le _)) (sub_nonneg.mpr (p.le _)))
    nlinarith only [mul_nonneg (p.nn a) (p.nn b)]

def missingSum (ps : List (Letter k)) := ∑ a,Channel.A ps a

theorem missingSum_eq (ps : List (Letter k)) :
    missingSum ps = E ps (fun s => (s.card:ℝ)) := by
  unfold missingSum Channel.A
  rw [← sumE]
  congr 1
  funext s
  simp

theorem missing_second (ps : List (Letter k)) :
    E ps (fun s => ((s.card:ℝ)^2)) ≤ missingSum ps + (missingSum ps)^2 := by
  have he (s : State k) : (s.card:ℝ)^2 = ∑ a,∑ b, doubleHit a b s := by
    have h : (s.card:ℝ) = ∑ a,absHit a s := by simp [absHit]
    rw [h,sq,sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    by_cases ha : a∈s <;> by_cases hb : b∈s <;> simp [absHit,doubleHit,ha,hb]
  simp_rw [he,sumE]
  have h (a : Fin k) : ∑ b,Both ps a b ≤ Channel.A ps a + Channel.A ps a*missingSum ps := by
    rw [← add_sum_erase _ _ (mem_univ a)]
    have e : Both ps a a = Channel.A ps a := by
      change E ps (doubleHit a a) = E ps (absHit a)
      congr 1
      funext s
      simp [doubleHit,absHit]
    rw [e]
    apply add_le_add_right
    unfold missingSum
    rw [mul_sum]
    refine (sum_le_sum (fun b hb => two_product_bound ps (Ne.symm (mem_erase.mp hb).1))).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun b _ _ =>
      mul_nonneg (hit_nn ps a) (hit_nn ps b))
  change ∑ a,∑ b,Both ps a b ≤ _
  refine (sum_le_sum (fun a _ => h a)).trans_eq ?_
  unfold missingSum
  rw [sum_add_distrib,← sum_mul,sq]

/-- Probability of positive missing count, with no assumption that
the hard posterior colour probabilities are equal. -/
theorem Z_missing_lower (ps : List (Letter k)) :
    missingSum ps/(1+missingSum ps) ≤ Channel.Z ps := by
  let B := missingSum ps
  have hB : 0 ≤ B := sum_nonneg (fun a _ => hit_nn ps a)
  have hb : 0 < 1+B := by positivity
  have point (s : State k) : 2*(1+B)*(s.card:ℝ) + (-(1+B)^2)*live s ≤ (s.card:ℝ)^2 := by
    unfold live
    split
    · rename_i h
      simp [h]
    · nlinarith only [sq_nonneg ((s.card:ℝ)-(1+B))]
  have h := Channel.mono ps point
  rw [Channel.linear,← missingSum_eq] at h
  have h₂ := missing_second ps
  change E ps (fun s => (s.card:ℝ)^2) ≤ B+B^2 at h₂
  change 2*(1+B)*B + (-(1+B)^2)*Channel.Z ps ≤ _ at h
  apply (div_le_iff₀ hb).mpr
  apply le_of_mul_le_mul_left _ hb
  change (1+B)*B ≤ (1+B)*(Channel.Z ps*(1+B))
  linarith only [h,h₂]

end Response.ERLower
#print axioms Response.ERLower.Z_missing_lower

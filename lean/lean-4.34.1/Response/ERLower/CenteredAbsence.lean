module

public import Response.ERLower.RawVariation
public import Response.ERLower.PriorWindow
@[expose] public section

/-! Short low-sector proof: split the scalar variation into absence
covariance plus a genuine two-missing-colour exception. -/
open Finset Real Response.ER
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {k : ℕ}

theorem live_erase_exact (a : Fin k) (s : State k) :
    live (s.erase a)-live s = -exactOne a s := by
  by_cases h : a∈s
  · by_cases he : s.erase a=∅
    · have H := insert_erase h
      rw [he] at H
      rw [← H]
      simp [live,exactOne]
    · have hs : s≠∅ := fun h' => by simp [h'] at h
      have ht : s≠{a} := fun h' => he (by simp [h'])
      simp [live, exactOne,he,hs,ht]
  · rw [erase_eq_of_notMem h]
    have ht : s≠{a} := fun h' => h (by simp [h'])
    simp [exactOne,ht]

theorem change_valid_exact (ps : List (Letter k)) (p q : Letter k) :
    Channel.Z (p::ps)-Channel.Z (q::ps) = -∑ a,(p.p a-q.p a)*Channel.X ps a := by
  unfold Channel.Z
  rw [E_erase_difference]
  simp_rw [live_erase_exact]
  have h (a : Fin k) : E ps (fun s => -exactOne a s) = -Channel.X ps a := by
    change E ps (fun s => -exactOne a s) = -E ps (exactOne a)
    simpa only [neg_one_mul] using E_scale ps (-1) (exactOne a)
  simp only [h,mul_neg,sum_neg_distrib]

theorem absence_unique_gap (ps : List (Letter k)) (a : Fin k) :
    0≤Channel.A ps a-Channel.X ps a ∧ Channel.A ps a-Channel.X ps a≤secondRow ps a := by
  constructor
  · exact sub_nonneg.mpr (X_le_A ps a)
  · change E ps (absHit a)-E ps (exactOne a)≤_
    rw [← E_subtract]
    unfold secondRow Both
    rw [← sumE]
    apply Channel.mono
    intro s
    by_cases h : a∈s
    · by_cases hs : s={a}
      · have hx : absHit a s-exactOne a s=0 := by simp [absHit,exactOne,h,hs]
        rw [hx]
        exact sum_nonneg (f:=fun b => doubleHit a b s) (fun b _ => by unfold doubleHit; split <;> norm_num)
      · have hn : (s.erase a).Nonempty := by
          by_contra hn
          have he : s.erase a=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
          have H := insert_erase h
          rw [he] at H
          exact hs H.symm
        obtain ⟨b,hb⟩ := hn
        have he : doubleHit a b s=1 := by simp [doubleHit,h,(mem_erase.mp hb).2]
        simp only [absHit,exactOne,h,hs,ite_true,ite_false,sub_zero]
        rw [← he]
        exact single_le_sum (f:=fun b => doubleHit a b s) (fun c _ => by unfold doubleHit; split <;> norm_num)
          (mem_erase.mpr ⟨(mem_erase.mp hb).1,mem_univ b⟩)
    · have hs : s≠{a} := fun hs => h (by simp [hs])
      simp [absHit,exactOne,h,hs,doubleHit]

theorem validity_centered_error (ps : List (Letter k)) (p q : Letter k) :
    |Channel.Z (p::ps)-Channel.Z (q::ps) + ∑ a,(p.p a-q.p a)*Channel.A ps a| ≤
      ∑ a,|p.p a-q.p a| * secondRow ps a := by
  rw [change_valid_exact,← sum_neg_distrib,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro a _
  have e : -((p.p a-q.p a)*Channel.X ps a)+(p.p a-q.p a)*Channel.A ps a =
      (p.p a-q.p a)*(Channel.A ps a-Channel.X ps a) := by ring
  rw [e,abs_mul,abs_of_nonneg (absence_unique_gap ps a).1]
  exact mul_le_mul_of_nonneg_left (absence_unique_gap ps a).2 (abs_nonneg _)

theorem row_quadratic_bound {A : Type} [Fintype A] (R : A → A → ℝ) (x : A → ℝ) {B : ℝ}
    (h : ∀ a b,0≤R a b) (hs : ∀ a b,R a b=R b a) (hrow : ∀ a,(∑ b,R a b)≤B) :
    (∑ a,∑ b,x a*x b*R a b)≤B*(∑ a,(x a)^2) := by
  have hpt (a b : A) : x a*x b*R a b≤((x a)^2*R a b+(x b)^2*R a b)/2 :=
    by nlinarith only [mul_nonneg (sq_nonneg (x a-x b)) (h a b)]
  have hi := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => hpt a b))
  simp only [← sum_div,sum_add_distrib] at hi
  have hSwap : (∑ a,∑ b,(x b)^2*R a b) = ∑ a,∑ b,(x a)^2*R a b := by
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    rw [hs b a]
  rw [hSwap] at hi
  have hB : (∑ a,∑ b,(x a)^2*R a b)≤B*(∑ a,(x a)^2) := by
    simp only [← mul_sum]
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro a _
    simpa only [mul_comm] using (mul_le_mul_of_nonneg_left (hrow a) (sq_nonneg (x a)))
  linarith only [hi,hB]

theorem constant_plus_row_bound {A : Type} [Fintype A] (M R : A → A → ℝ) (x : A → ℝ) {c B : ℝ}
    (hM : ∀ a b,M a b=c+R a b)
    (h : ∀ a b,0≤R a b) (hs : ∀ a b,R a b=R b a) (hrow : ∀ a,(∑ b,R a b)≤B) :
    (∑ a,∑ b,x a*x b*M a b)≤c*(∑ a,x a)^2+B*(∑ a,(x a)^2) := by
  have h₁ := row_quadratic_bound R x h hs hrow
  have e : (∑ a,∑ b,x a*x b*M a b) =
      c*(∑ a,x a)^2+(∑ a,∑ b,x a*x b*R a b) := by
    simp_rw [hM,mul_add,sum_add_distrib]
    congr 1
    simp only [← sum_mul,← mul_sum]
    ring
  rw [e]
  linarith only [h₁]

end Response.ERLower

#print axioms Response.ERLower.validity_centered_error
#print axioms Response.ERLower.constant_plus_row_bound

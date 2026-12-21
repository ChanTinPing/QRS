module

public import Response.Regular.Sites
@[expose] public section

noncomputable section
namespace Response.Regular
variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I] [DecidableEq A]

omit [DecidableEq I] in
def marks (j : I → Bool) : ℝ := ∑ i, if j i then (1:ℝ) else 0

theorem marks_factorial (j : I → Bool) :
    marks j * (marks j - 1) =
    ∑ i, ∑ k, if i ≠ k ∧ j i = true ∧ j k = true then (1:ℝ) else 0 := by
  have h (i k) :
      (if i ≠ k ∧ j i = true ∧ j k = true then (1:ℝ) else 0) =
        (if j i then (1:ℝ) else 0)*(if j k then (1:ℝ) else 0) -
        if i = k then (if j i then (1:ℝ) else 0) else 0 := by
    by_cases e : i = k
    · subst k; cases g : j i <;> simp
    · cases l : j i <;> cases r : j k <;> simp [e]
  simp only [h,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,
    ← Finset.mul_sum,← Finset.sum_mul,marks]
  ring

/-- First and second factorial moments. A sublaw or conditional law
may be used if Z times its mass is at most the iid mass. -/
theorem site_moments (p : A → ℝ) (w : (I → A) → ℝ) (J : (I → A) → I → Bool)
    {t Z : ℝ} (hp : ∀ a, 0 ≤ p a) (np : ∑ a, p a = 1)
    (ht : 2*t ≤ 1) (hz : 0 < Z)
    (dom : ∀ f, Z*w f ≤ ∏ i, p (f i))
    (mass : ∀ f i, J f i = true → t ≤ p (f i))
    (unique : ∀ f i, J f i = true → ∀ j, f j = f i → j = i) :
    let d := Fintype.card I
    (∑ f, w f * marks (J f)) ≤ d*(1-t)^(d-1)/Z ∧
    (∑ f, w f * (marks (J f)*(marks (J f)-1))) ≤
      (d:ℝ)^2*(1-2*t)^(d-2)/Z := by
  intro d
  have pin (S : Finset I) (E : (I → A) → Prop) [DecidablePred E]
      (small : S.card*t ≤ 1) (forced : ∀ f, E f → ∀ i ∈ S, J f i = true) :
      (∑ f, Z * (w f * (if E f then 1 else 0))) ≤ (1-S.card*t)^(d-S.card) := by
    refine le_trans (Finset.sum_le_sum fun f _ => ?_) (single_sites p S E hp np small
      (fun f h i hi => mass f i (forced f h i hi))
      (fun f h i hi => unique f i (forced f h i hi)))
    split <;> simp [dom]
  constructor
  · rw [le_div_iff₀ hz,mul_comm,Finset.mul_sum]
    have h (i : I) :
        (∑ f, Z * (w f * (if J f i then 1 else 0))) ≤ (1-t)^(d-1) := by
      simpa using pin {i} (fun f => J f i = true) (by simp; linarith)
        (fun f g k hk => by simpa [Finset.mem_singleton.mp hk] using g)
    simp only [marks, Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa [d] using Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  · rw [le_div_iff₀ hz,mul_comm,Finset.mul_sum]
    have h (i k : I) :
        (∑ f, Z * (w f * (if i ≠ k ∧ J f i = true ∧ J f k = true then 1 else 0))) ≤
        (1-2*t)^(d-2) := by
      by_cases e : i=k
      · simp only [e,ne_eq,not_true_eq_false,false_and,↓reduceIte,mul_zero,Finset.sum_const_zero]
        exact pow_nonneg (sub_nonneg.mpr ht) _
      have card : ({i,k} : Finset I).card = 2 := by simp [e]
      have u := pin {i,k} (fun f => i ≠ k ∧ J f i = true ∧ J f k = true)
        (by simpa [card] using ht) (by
          intro f g l hl
          simp only [Finset.mem_insert,Finset.mem_singleton] at hl
          rcases hl with rfl|rfl
          · exact g.2.1
          · exact g.2.2)
      simpa only [card,Nat.cast_ofNat] using u
    simp only [marks_factorial,Finset.mul_sum]
    rw [Finset.sum_comm]
    have u := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      Finset.sum_le_sum (s:=Finset.univ) fun k _ => h i k
    simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at u
    refine le_trans ?_ (u.trans_eq (by unfold d; ring))
    exact le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_comm)

end Response.Regular

module

public import BookPrivateCavitySameMOverlap
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Filter JSP960.CodegreeMomentAssembly
open scoped Topology BigOperators

variable {X : ℕ → Type*}

noncomputable def within (f : X n → ℝ) (z r : ℝ) (x : X n) : Bool :=
  decide (|f x-z|<r)

theorem within_disjoint (f : X n → ℝ) (a b r : ℝ) (hsep : 2*r≤|a-b|) (x : X n)
    (ha : within f a r x=true) : within f b r x=false := by
  simp only [within,decide_eq_true_eq] at ha
  simp only [within,decide_eq_false_iff_not]
  intro hb
  have h : |a-b|≤|a-f x|+|f x-b| := by
    rw [show a-b=(a-f x)+(f x-b) by ring]
    exact abs_add_le _ _
  rw [abs_sub_comm a (f x)] at h
  linarith

variable [∀ n,Fintype (X n)] [∀ n,DecidableEq (X n)]

theorem tendsto_TV_one_of_separated_centers
    (P Q : ∀ n,OutcomeLaw (X n)) (f : ∀ n,X n→ℝ) (a b r : ℝ)
    (hsep : 2*r≤|a-b|)
    (hTrue : Tendsto (fun n => prob (P n) (within (f n) a r)) atTop (𝓝 1))
    (hStatic : Tendsto (fun n => overlapProb (P n) (Q n)
      (fun x => !(within (f n) b r x))) atTop (𝓝 0)) :
    Tendsto (fun n => finiteTV (P n) (Q n)) atTop (𝓝 1) := by
  apply tendsto_TV_one_of_overlap_event P Q (fun n => within (f n) a r) hTrue
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hStatic
  · exact Eventually.of_forall fun n => overlap_nonneg _ _ _
  · exact Eventually.of_forall fun n => by
      unfold overlapProb
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (le_min (fullWeight_nonneg _ _) (fullWeight_nonneg _ _))
      change bit (within (f n) a r x) ≤ bit (!(within (f n) b r x))
      cases h : within (f n) a r x
      · cases hb : within (f n) b r x <;> simp [bit,hb]
      · rw [within_disjoint _ _ _ _ hsep x h]
        simp [bit,h]

end JSP960.BookPrivateCavity.SameM

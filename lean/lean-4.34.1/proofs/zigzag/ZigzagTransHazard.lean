module

public import ZigzagLocalHazard
@[expose] public section

/-! Append a finite list of avoidance rules to a possibly very rare
initial event. Only the appended list pays the squared-marginal and
neighbor penalties. The upper estimate permits zero final mass. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
variable {X I : Type} [DecidableEq X]
variable {B : Finset X} {o : X → ℝ} {s : I → Finset X} {D A J : Finset I}

def links (s : I → Finset X) (J : Finset I) (i : I) :=
  J.filter (fun j => i ≠ j ∧ ¬ Disjoint (s j) (s i))

def damage (B : Finset X) (o : X → ℝ) (s : I → Finset X) (J : Finset I) (i : I) :=
  ∑ j ∈ links s J i, cubePairMass B o s i j

def surv (B : Finset X) (o : X → ℝ) (s : I → Finset X) (D : Finset I) :=
  oddsProbability B o (cubeAvoid s D)

omit [DecidableEq X] in
theorem surv_nn (hn : ∀ x, 0 ≤ o x) (B : Finset X) (s : I → Finset X) (D : Finset I) :
    0 ≤ surv B o s D := oddsProbability_nonneg _ _ hn _

omit [DecidableEq X] in
theorem surv_anti (hn : ∀ x, 0 ≤ o x) (B : Finset X) (s : I → Finset X) (hd : D ⊆ J) :
    surv B o s J ≤ surv B o s D :=
  oddsProbability_mono B o hn (fun _ _ h i hi => h i (hd hi))

omit [DecidableEq X] in
theorem surv_step (B : Finset X) (o : X → ℝ) (s : I → Finset X) (D : Finset I) (i : I) :
    surv B o s (insert i D) = surv B o s D -
      oddsProbability B o (fun S => s i ⊆ S ∧ cubeAvoid s D S) := by
  unfold surv
  rw [oddsProbability_congr B o (P := cubeAvoid s (insert i D))
    (Q := fun S => cubeAvoid s D S ∧ ¬ s i ⊆ S) (fun S _ => by
      simp only [cubeAvoid,mem_insert,or_imp,forall_and,forall_eq]
      exact and_comm),oddsProbability_sub_event]
  congr 1
  exact oddsProbability_congr _ _ (fun _ _ => and_comm)

omit [DecidableEq X] in
theorem lower_step (hn : ∀ x, 0 ≤ o x) (B : Finset X) (s : I → Finset X) (D : Finset I) (i : I) :
    surv B o s D * (1 - cubeMarginal B o s i) ≤ surv B o s (insert i D) := by
  rw [surv_step,mul_sub,mul_one,mul_comm _ (cubeMarginal _ _ _ _)]
  exact sub_le_sub_left (oddsProbability_opposite B o hn _ _ (fun _ _ h _ h' => h'.trans h)
    (fun _ _ h _ d j hj sub => d j hj (sub.trans h))) _

theorem upper_step (hn : ∀ x, 0 ≤ o x) (hb : ∀ i, s i ⊆ B) (hd : D ⊆ J) (i : I) (hi : i ∉ D) :
    surv B o s (insert i D) ≤ surv B o s D * exp (damage B o s J i - cubeMarginal B o s i) := by
  by_cases pos : 0 < surv B o s D
  · let N := D.filter (fun j => Disjoint (s j) (s i))
    let M := D.filter (fun j => ¬ Disjoint (s j) (s i))
    have e : N ∪ M = D := by ext; simp only [N,M,mem_union,mem_filter]; tauto
    have p := (cubeAvoid_conditioned_bounds B (s i) o hn (hb i) s N M
      (fun _ h => (mem_filter.mp h).2) (e.symm ▸ pos : 0 < surv B o s (N ∪ M))).1
    rw [e] at p
    have m : (∑ j ∈ M, cubePairMass B o s i j) ≤ damage B o s J i := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        have h := mem_filter.mp hj
        exact mem_filter.mpr ⟨hd h.1,fun eq => hi (eq.symm ▸ h.1),h.2⟩
      exact fun _ _ _ => oddsProbability_nonneg _ _ hn _
    have h := (le_div_iff₀ pos).mp ((sub_le_sub_left m (cubeMarginal B o s i)).trans p)
    rw [surv_step]
    exact le_trans (by linarith only [h] : _ ≤ surv B o s D * (damage B o s J i - cubeMarginal B o s i + 1))
      (mul_le_mul_of_nonneg_left (add_one_le_exp _) pos.le)
  have hz := (surv_nn hn B s D).antisymm (not_lt.mp pos)
  rw [← hz,zero_mul]
  exact (surv_anti hn B s (subset_insert _ _)).trans hz.ge

theorem lower_factor {x : ℝ} (_hx : 0 ≤ x) (h : x ≤ 1/2) :
    exp (-(x+2*x^2)) ≤ 1-x := by
  have p : 0 < 1-x := by linarith
  rw [← Real.le_log_iff_exp_le p]
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at a
  have b : (1-x)⁻¹ ≤ 1 + x + 2*x^2 := by
    apply (inv_le_iff_one_le_mul₀ p).mpr
    nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]
  linarith

omit [DecidableEq X] in
theorem lower (hn : ∀ x, 0 ≤ o x) (B : Finset X) (s : I → Finset X) (D : Finset I)
    (small : ∀ i ∈ A, cubeMarginal B o s i ≤ 1/2) :
    surv B o s D * exp (-(∑ i ∈ A, (cubeMarginal B o s i + 2*(cubeMarginal B o s i)^2))) ≤
      surv B o s (A ∪ D) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have hh := small i (mem_insert_self _ _)
    have h := ih (fun j hj => small j (mem_insert_of_mem hj))
    rw [sum_insert hi,add_comm _ (∑ j ∈ A, _),neg_add,exp_add,← mul_assoc,insert_union]
    exact (mul_le_mul h (lower_factor (oddsProbability_nonneg _ _ hn _) hh)
      (exp_pos _).le (surv_nn hn _ _ _)).trans (lower_step hn B s _ i)

theorem upper (hn : ∀ x, 0 ≤ o x) (hb : ∀ i, s i ⊆ B)
    (hd : Disjoint A D) (hj : A ∪ D ⊆ J) :
    surv B o s (A ∪ D) ≤ surv B o s D *
      exp (∑ i ∈ A, (damage B o s J i - cubeMarginal B o s i)) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have hd' := disjoint_insert_left.mp hd
    rw [insert_union] at hj ⊢
    have sub := (subset_insert i (A ∪ D)).trans hj
    have h := ih hd'.2 sub
    rw [sum_insert hi,add_comm _ (∑ j ∈ A, _),exp_add,← mul_assoc]
    exact (upper_step hn hb sub i (by simp [hi,hd'.1])).trans
      (mul_le_mul_of_nonneg_right h (exp_pos _).le)
#print axioms upper

end Response.Zigzag.Replica.FibreRepair.Transition
end

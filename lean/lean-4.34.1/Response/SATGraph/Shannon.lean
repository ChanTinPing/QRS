module

public import Response.SATGraph.Normalization
@[expose] public section

/-!
# Finite entropy accounts on observable laws

Injective coding need only hold on the support. The two parts of an
observation may use different alphabets on the two sides of a comparison.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem avg_congr {p : Probe.Law X} {f g : X → ℝ}
    (h : ∀ x, 0 < p.w x → f x = g x) : avg p f = avg p g := by
  apply sum_congr rfl
  intro x _
  rcases (p.nonneg x).eq_or_lt with hx | hx
  · rw [← hx,zero_mul,zero_mul]
  rw [h x hx]

theorem max_one (q : Probe.Law X) (x : X) : q.w x ≤ 1 :=
  (single_le_sum (s := univ) (f := q.w) (fun i _ => q.nonneg i) (mem_univ x)).trans_eq q.total

def joint (q : Probe.Law X) (K : X → Probe.Law Y) : Probe.Law (X × Y) where
  w z := q.w z.1 * (K z.1).w z.2
  nonneg z := mul_nonneg (q.nonneg _) ((K _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Probe.Law.total,mul_one]

theorem avg_joint (q : Probe.Law X) (K : X → Probe.Law Y) (f : X × Y → ℝ) :
    avg (joint q K) f = avg q (fun x => avg (K x) (fun y => f (x,y))) := by
  unfold avg
  rw [Fintype.sum_prod_type]
  simp only [joint,Finset.mul_sum,mul_assoc]

theorem entropy_own (p : Probe.Law X) :
    Profile.entropy p = avg p (fun x => -log (p.w x)) := by
  simp [avg,Profile.entropy]

theorem chain (q : Probe.Law X) (K : X → Probe.Law Y) :
    Profile.entropy (joint q K) = Profile.entropy q + avg q (fun x => Profile.entropy (K x)) := by
  rw [entropy_own]
  calc
    _ = avg (joint q K) (fun z => -log (q.w z.1) + -log ((K z.1).w z.2)) := by
      apply avg_congr
      intro z hz
      change 0 < q.w z.1 * (K z.1).w z.2 at hz
      have h := mul_ne_zero_iff.mp hz.ne'
      simp only [joint,Real.log_mul h.1 h.2,neg_add]
    _ = _ := by simp only [avg_joint,Probe.add,avg_const,entropy_own]

private theorem entropy_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0 < x → 0 < y) : x * log y + x ≤ x * log x + y := by
  rcases hx.eq_or_lt with h₀|hx
  · simpa [← h₀]
  have h' := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (h hx) hx)) hx.le
  rw [log_div (h hx).ne' hx.ne', mul_sub x (_/_), mul_div_cancel₀ _ hx.ne'] at h'
  linarith

theorem entropy_mix (q : Probe.Law X) (K : X → Probe.Law Y) :
    avg q (fun x => Profile.entropy (K x)) ≤ Profile.entropy (mix q K) := by
  rw [entropy_own,avg_mix]
  apply sum_le_sum
  intro x _
  rcases (q.nonneg x).eq_or_lt with h | h
  · rw [← h,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ h.le
  have ht := sum_le_sum (s := univ) fun y _ =>
    entropy_tangent ((K x).nonneg y) ((mix q K).nonneg y) (fun hy => mix_pos h hy)
  rw [sum_add_distrib,sum_add_distrib,Probe.Law.total,Probe.Law.total] at ht
  simp only [Profile.entropy,avg,mul_neg,Finset.sum_neg_distrib]
  linarith

theorem entropy_push_eq (q : Probe.Law X) (F : X → Y)
    (hin : ∀ x x', 0 < q.w x → 0 < q.w x' → F x = F x' → x = x') :
    Profile.entropy (push q F) = Profile.entropy q := by
  rw [entropy_own,avg_push,entropy_own]
  apply avg_congr
  intro x hx
  have he : (push q F).w (F x) = q.w x := by
    change (∑ i, q.w i * (if F i = F x then 1 else 0)) = _
    rw [sum_eq_single x]
    · simp
    · intro i _ hne
      rcases (q.nonneg i).eq_or_lt with h | h
      · simp [← h]
      simp [show F i ≠ F x from fun e => hne (hin i x h hx e)]
    · simp
  rw [he]

theorem entropy_push_le (q : Probe.Law X) (F : X → Y) :
    Profile.entropy (push q F) ≤ Profile.entropy q := by
  rw [entropy_own,avg_push,entropy_own]
  apply sum_le_sum
  intro x _
  rcases (q.nonneg x).eq_or_lt with h | h
  · rw [← h,zero_mul,zero_mul]
  have he : q.w x ≤ (push q F).w (F x) := by
    have hp := single_le_sum (s := univ) (f := fun i => q.w i * (atom (F i)).w (F x))
      (fun i _ => mul_nonneg (q.nonneg _) ((atom _).nonneg _)) (mem_univ x)
    simpa [push,mix,avg,atom] using hp
  exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log h he)) h.le

theorem entropy_coded (q : Probe.Law X) (K : X → Probe.Law Y) (F : X × Y → Z)
    (hin : ∀ u v, 0 < (joint q K).w u → 0 < (joint q K).w v → F u = F v → u = v) :
    Profile.entropy (push (joint q K) F) =
      Profile.entropy q + log (Fintype.card Y) - avg q (fun x => flatCost (K x)) := by
  rw [entropy_push_eq _ _ hin,chain]
  simp only [flatCost,avg_sub,avg_const]
  ring

theorem entropy_uniform [Nonempty X] :
    Profile.entropy (uniform X) = log (Fintype.card X) := by
  rw [entropy_own]
  have h (x : X) : -log ((uniform X).w x) = log (Fintype.card X) := by
    simp [uniform]
  simp only [h,avg_const]

theorem entropy_relabel (q : Probe.Law X) (Y : Type) [Fintype Y] (F : X ≃ Y) :
    Profile.entropy (push q F) = Profile.entropy q :=
  entropy_push_eq q F (fun _ _ _ _ h => F.injective h)

/-- A random relabelling with the label itself forgotten. -/
theorem entropy_forget (q : Probe.Law X) (p : Probe.Law Z) (F : Z → X → Y)
    (h : ∀ z x y, 0 < q.w x → 0 < q.w y → F z x = F z y → x = y) :
    Profile.entropy q ≤ Profile.entropy (mix p (fun z => push q (F z))) := by
  have he := entropy_mix p (fun z => push q (F z))
  simpa only [fun z => entropy_push_eq q (F z) (h z),avg_const] using he

end Response.SATGraph

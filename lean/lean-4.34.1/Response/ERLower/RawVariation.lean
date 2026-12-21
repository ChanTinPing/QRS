module

public import Response.ERLower.LowAssembly
public import Response.ERLower.StepExchange
@[expose] public section

/-! One common bounded test works for the whole readout, so a path of
replacements pays a single L1 charge, not a separate charge per colour. -/
open Finset Real Response.ER
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {k : ℕ}

theorem E_abs_bound (ps : List (Letter k)) (f : State k → ℝ) {B : ℝ} (h : ∀ s,|f s|≤ B) :
    |E ps f|≤B := by
  have h₁ := Channel.mono ps (fun s => (abs_le.mp (h s)).1)
  have h₂ := Channel.mono ps (fun s => (abs_le.mp (h s)).2)
  rw [Channel.const] at h₁ h₂
  exact abs_le.mpr ⟨h₁,h₂⟩

theorem step_abs_bound (p : Letter k) (f : State k → ℝ) (h : ∀ s,|f s|≤1) (s : State k) :
    |Channel.step p f s|≤1 := by
  have hw : 0≤1-∑ a,p.p a := sub_nonneg.mpr p.sub
  unfold Channel.step
  refine (abs_add_le _ _).trans ?_
  have hterm : (∑ a,|p.p a*f (s.erase a)|) ≤ ∑ a,p.p a := by
    apply sum_le_sum
    intro a _
    rw [abs_mul,abs_of_nonneg (p.nn a),← mul_one (p.p a)]
    simp only [mul_one]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (h (s.erase a)) (p.nn a)
  have hsum := (abs_sum_le_sum_abs _ _).trans hterm
  rw [abs_mul,abs_of_nonneg hw]
  have h₁ := mul_le_mul_of_nonneg_left (h s) hw
  linarith only [h₁,hsum]

theorem step_diff (p q : Letter k) (f : State k → ℝ) (s : State k) :
    Channel.step p f s-Channel.step q f s =
      ∑ a,(p.p a-q.p a)*(f (s.erase a)-f s) := by
  unfold Channel.step
  simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul]
  ring

theorem step_diff_abs (p q : Letter k) (f : State k → ℝ) (h : ∀ s,|f s|≤1) (s : State k) :
    |Channel.step p f s-Channel.step q f s| ≤ 2*(∑ a,|p.p a-q.p a|) := by
  rw [step_diff]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  rw [abs_mul,mul_comm 2]
  have h' : |f (s.erase a)-f s|≤2 := (abs_sub _ _).trans (by linarith [h (s.erase a),h s])
  exact mul_le_mul_of_nonneg_left h' (abs_nonneg _)

theorem E_subtract (ps : List (Letter k)) (f g : State k → ℝ) :
    E ps (fun s => f s-g s) = E ps f-E ps g := by
  simpa [sub_eq_add_neg] using Channel.linear ps 1 (-1) f g

theorem E_array_diff {n : ℕ} (p q : Fin n → Letter k) (f : State k → ℝ)
    (h : ∀ s,|f s|≤1) :
    |E (List.ofFn p) f-E (List.ofFn q) f| ≤ 2*(∑ i,∑ a,|(p i).p a-(q i).p a|) := by
  induction n generalizing f with
  | zero => simp [E]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,E,E,Fin.sum_univ_succ,mul_add]
    refine (abs_sub_le _ (E (List.ofFn (p ∘ Fin.succ)) (Channel.step (q 0) f)) _).trans ?_
    apply add_le_add
    · simp only [Function.comp_def]
      rw [← E_subtract]
      exact E_abs_bound _ _ (step_diff_abs (p 0) (q 0) f h)
    · exact ih (p ∘ Fin.succ) (q ∘ Fin.succ) _ (step_abs_bound _ _ h)

theorem raw_array_l1 {n : ℕ} (p q : Fin n → Letter k) :
    (∑ a,|rawLetter (List.ofFn p) a-rawLetter (List.ofFn q) a|) ≤
      2*(∑ i,∑ a,|(p i).p a-(q i).p a|) := by
  let δ := fun a => rawLetter (List.ofFn p) a-rawLetter (List.ofFn q) a
  let sgn := fun a : Option (Fin k) => if 0≤δ a then (1:ℝ) else -1
  let f := fun s => ∑ a,sgn a*readLetter a s
  have habs (s : State k) : |f s|≤1 := by
    unfold f
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hsgn (a : Option (Fin k)) : |sgn a|=1 := by unfold sgn; split <;> norm_num
    simp_rw [abs_mul,hsgn,one_mul,abs_of_nonneg (read_letter_nn _ _)]
    rw [read_letter_sum]
    unfold live
    split <;> norm_num
  have h := E_array_diff p q f habs
  unfold f at h
  simp_rw [E_general_sum,E_scale] at h
  rw [← sum_sub_distrib] at h
  simp_rw [← mul_sub] at h
  change |∑ a,sgn a*δ a| ≤ _ at h
  have e (a : Option (Fin k)) : sgn a*δ a=|δ a| := by
    unfold sgn
    split
    · rename_i h
      rw [one_mul,abs_of_nonneg h]
    · rename_i h
      rw [neg_one_mul,abs_of_nonpos (le_of_not_ge h)]
  simp_rw [e] at h
  rw [abs_of_nonneg (sum_nonneg (fun _ _ => abs_nonneg _))] at h
  exact h

theorem raw_array_square {n : ℕ} (p q : Fin n → Letter k) :
    (∑ a,|rawLetter (List.ofFn p) a-rawLetter (List.ofFn q) a|)^2 ≤
      4*(n:ℝ)*k*(∑ i,normChange (p i) (q i)) := by
  have h := pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (raw_array_l1 p q) 2
  let F := fun a : Fin n × Fin k => |(p a.1).p a.2-(q a.1).p a.2|
  have hC := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n × Fin k)) (fun _ => (1:ℝ)) F
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul] at hC
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hC
  simp only [F,sq_abs,normChange] at hC ⊢
  nlinarith only [h,hC]

end Response.ERLower

#print axioms Response.ERLower.raw_array_l1
#print axioms Response.ERLower.raw_array_square

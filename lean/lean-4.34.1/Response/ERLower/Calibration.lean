module

public import Response.ERLower.StepExchange
public import Response.ERLower.PosteriorRead
@[expose] public section

/-! Conditional calibration really centres the cavity numerator. The
expectation is over distinct, conditionally independent input slots,
with the already disclosed priors kept fixed. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {X : Type} [Fintype X] {k n : ℕ}

theorem tensor_cons (m : Fin (n+1) → Probe.Law X) (f : (Fin (n+1) → X) → ℝ) :
    avg (tensor m) f =
      avg (m 0) (fun x => avg (tensor (fun i => m i.succ)) (fun u => f (@Fin.cons n (fun _ => X) x u))) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
  unfold avg
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro u _
  change (∏ i,(m i).w ((@Fin.cons n (fun _ => X) x u) i))*f (@Fin.cons n (fun _ => X) x u) =
      (m 0).w x*((∏ i,(m i.succ).w (u i))*f (@Fin.cons n (fun _ => X) x u))
  rw [Fin.prod_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ,mul_assoc]

theorem tensor_channel_mean (m : Fin n → Probe.Law X) (p : Fin n → X → Letter k)
    (f : State k → ℝ) :
    avg (tensor m) (fun a => E (List.ofFn fun i => p i (a i)) f) =
      E (List.ofFn fun i => meanLetter (m i) (p i)) f := by
  induction n generalizing f with
  | zero => simp [E,avg_const]
  | succ n ih =>
    rw [tensor_cons]
    have he (x : X) (u : Fin n → X) :
        (List.ofFn (fun i => p i ((@Fin.cons n (fun _ => X) x u) i))) =
          p 0 x :: List.ofFn (fun i => p i.succ (u i)) := by simp [List.ofFn_succ]
    simp_rw [he,E]
    have hh (x : X) : avg (tensor (fun i : Fin n => m i.succ)) (fun u =>
        E (List.ofFn fun j : Fin n => p j.succ (u j)) (Channel.step (p 0 x) f)) =
        E (List.ofFn fun j : Fin n => meanLetter (m j.succ) (p j.succ)) (Channel.step (p 0 x) f) :=
      ih _ _ _
    simp_rw [hh]
    rw [← E_avg_commute]
    simp_rw [avg_step]
    conv_rhs => rw [List.ofFn_succ,E]

theorem centered_numerator (m : Fin n → Probe.Law X) (p : Fin n → X → Letter k)
    (q : Fin n → Letter k) (hc : ∀ i, meanLetter (m i) (p i) = q i)
    (a : Option (Fin k)) :
    avg (tensor m) (fun x => numerator (List.ofFn fun i => p i (x i)) (List.ofFn q) a) = 0 := by
  unfold numerator rawLetter
  rw [avg_sub,Probe.scale]
  have h₁ := tensor_channel_mean m p (readLetter a)
  have h₂ := tensor_channel_mean m p (live (k:=k))
  simp_rw [hc] at h₁ h₂
  unfold Channel.Z
  rw [h₁,h₂]
  unfold normalizedLetter rawLetter Channel.Z
  have hZ : 0 ≤ Channel.Z (List.ofFn q) := (channel_z_mem _).1
  by_cases h0 : Channel.Z (List.ofFn q) = 0
  · have h : rawLetter (List.ofFn q) a = 0 := by
      have z := single_le_sum (s:=(univ : Finset (Option (Fin k))))
        (f:=rawLetter (List.ofFn q)) (fun t _ => raw_letter_nn _ _) (mem_univ a)
      rw [raw_letter_sum,h0] at z
      exact le_antisymm z (raw_letter_nn _ _)
    change rawLetter (List.ofFn q) a -
      rawLetter (List.ofFn q) a / Channel.Z (List.ofFn q) * Channel.Z (List.ofFn q) = 0
    simp [h,h0]
  · change rawLetter (List.ofFn q) a -
      rawLetter (List.ofFn q) a / Channel.Z (List.ofFn q) * Channel.Z (List.ofFn q) = 0
    rw [div_mul_cancel₀ _ h0,sub_self]

theorem centered_numerator_effect (m : Fin n → Probe.Law X) (p : Fin n → X → Letter k)
    (q : Fin n → Letter k) (hc : ∀ i, meanLetter (m i) (p i) = q i)
    (a : Option (Fin k)) :
    avg (tensor m) (fun x => (numerator (List.ofFn fun i => p i (x i)) (List.ofFn q) a)^2) ≤
      (∑ i,effectAt m i (fun x => numerator (List.ofFn fun i => p i (x i)) (List.ofFn q) a))/2 := by
  let f : (Fin n → X) → ℝ := fun x => numerator (List.ofFn fun i => p i (x i)) (List.ofFn q) a
  have h := variance_tensor m (univ : Finset (Fin n)) f (fun x y h =>
    congrArg f (funext fun i => h i (mem_univ i)))
  unfold finiteVar at h
  rw [centered_numerator m p q hc a,zero_pow (by decide : (2:ℕ)≠0),sub_zero] at h
  exact h

end Response.ERLower

#print axioms Response.ERLower.centered_numerator_effect

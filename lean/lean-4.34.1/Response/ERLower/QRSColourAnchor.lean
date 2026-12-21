module

public import Response.ERLower.QRSColourER
@[expose] public section

/-! Exact values at the two disclosure endpoints. The no-disclosure
value uses a positive physical baseline; full disclosure retains the
baseline entropy, without filling a zero-likelihood outcome. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Channel
noncomputable section
namespace Response.ERLower.QRSColour

variable {k : ℕ}

def revealedLetter (b : Option (Fin k)) : Letter k where
  p a := if b=some a then 1 else 0
  nn a := by split <;> norm_num
  sub := by
    cases b with
    | none => simp
    | some c =>
      have h (a : Fin k) : (if some c=some a then (1:ℝ) else 0) = if a=c then 1 else 0 := by
        simp [eq_comm]
      simp_rw [h]
      simp

theorem revealed_step (b : Option (Fin k)) (f : State k → ℝ) (s : State k) :
    Channel.step (revealedLetter b) f s = f (eraseNamed b s) := by
  cases b with
  | none => simp [Channel.step,revealedLetter,eraseNamed]
  | some c =>
    have h (a : Fin k) : (if some c=some a then (1:ℝ) else 0) = if a=c then 1 else 0 := by
      simp [eq_comm]
    simp only [Channel.step,revealedLetter,eraseNamed]
    simp_rw [h,ite_mul,one_mul,zero_mul]
    simp

theorem revealed_word_eval (bs : List (Option (Fin k))) (f : State k → ℝ) :
    E (bs.map revealedLetter) f = f (bs.foldr eraseNamed univ) := by
  induction bs generalizing f with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,E,ih]
    simp only [revealed_step,List.foldr_cons]

theorem entropy_indicator (z : ℝ) (_hz : 0<z) {b : ℝ} (hb : b=0 ∨ b=1) :
    entropyMass (b/z) = b*(-log z/z) := by
  rcases hb with rfl|rfl
  · simp [entropyMass]
  · simp [entropyMass,div_eq_mul_inv,log_inv,mul_comm]

theorem full_reveal_entropy {X : Type} [Fintype X] (μ : Probe.Law X) (f : X → ℝ)
    (z : ℝ) (hz : 0<z) (hf : ∀ x, f x=0 ∨ f x=1) (hc : avg μ f=z) :
    avg μ (fun x => entropyMass (f x/z))=-log z := by
  have h (x : X) := entropy_indicator z hz (hf x)
  simp_rw [h,scale_right,hc]
  field_simp

theorem actual_full_reveal_star {X : Type} [Fintype X] {n : ℕ}
    (m : Fin n → Probe.Law X) (label : Fin n → X → Option (Fin k))
    (q : Fin n → Letter k) (hc : ∀ i, meanLetter (m i) (fun x => revealedLetter (label i x))=q i)
    (hz : 0<Channel.Z (List.ofFn q)) :
    avg (tensor m) (fun x =>
      entropyMass (Channel.Z (List.ofFn (fun i => revealedLetter (label i (x i))))/Channel.Z (List.ofFn q))) =
      -log (Channel.Z (List.ofFn q)) := by
  apply full_reveal_entropy _ _ _ hz
  · intro x
    let bs : List (Option (Fin k)) := List.ofFn fun i => label i (x i)
    have hBs : List.ofFn (fun i => revealedLetter (label i (x i))) = bs.map revealedLetter := by
      simp [bs,List.map_ofFn,Function.comp_def]
    rw [hBs]
    unfold Channel.Z
    rw [revealed_word_eval]
    unfold live
    split <;> simp
  · have h := tensor_channel_mean m (fun i x => revealedLetter (label i x)) live
    simp_rw [hc] at h
    exact h

theorem actual_no_reveal_degree {I : Type} [Fintype I] (n : ℕ)
    (p : I → Letter k) (v : I → ℝ) (r : ℝ) (hr : 0<r)
    (a : Fin k) (h : ∀ i, r≤1-(p i).p a) :
    degreeStar n p p v=0 := by
  have hp (x : Fin n → I) : 0<Channel.Z (oldWord p x) := by
    have H := fixed_colour_floor r hr.le (oldWord p x) a
      (fun t ht => by
        obtain ⟨i,hi⟩ := List.mem_ofFn.mp ht
        exact hi ▸ h (x i))
    exact (pow_pos hr _).trans_le H
  unfold degreeStar degreeRead
  simp_rw [div_self (hp _).ne',entropyMass,log_one,mul_zero,sum_const_zero]

theorem actual_no_reveal_ER {I : Type} [Fintype I] (d : ℝ)
    (p : I → Letter k) (v : I → ℝ) (r : ℝ) (hr : 0<r)
    (a : Fin k) (h : ∀ i, r≤1-(p i).p a) : erStar d p p v=0 := by
  unfold erStar
  simp_rw [actual_no_reveal_degree _ p v r hr a h,mul_zero,tsum_zero]

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.actual_full_reveal_star
#print axioms Response.ERLower.QRSColour.actual_no_reveal_ER
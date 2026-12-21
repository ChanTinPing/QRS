module

public import Response.ERLower.ChannelSlots
public import Response.ERLower.HeadMoments
public import Response.ERLower.LowAssembly
@[expose] public section

/-! The conditional variance over all reported colors is paid by one
physical replacement at a time. No invalid prior is included here. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {X : Type} [Fintype X] {k n : ℕ}

def word (p : X → Letter k) (x : Fin n → X) : List (Letter k) := List.ofFn (p ∘ x)

def numeratorEnergy (ps qs : List (Letter k)) := ∑ a,(numerator ps qs a)^2

def numeratorMove (ps rs qs : List (Letter k)) :=
  ∑ a,(numerator ps qs a-numerator rs qs a)^2

def rawMove (ps rs : List (Letter k)) :=
  (∑ a,(Channel.X ps a-Channel.X rs a)^2)+(Wild ps-Wild rs)^2

def validMove (ps rs : List (Letter k)) := (Channel.Z ps-Channel.Z rs)^2

def chargedMove (B : ℝ) (ps rs : List (Letter k)) :=
  2*rawMove ps rs + 2*B*validMove ps rs

theorem numeratorMove_bound (ps rs qs : List (Letter k)) {B : ℝ}
    (h : (∑ a,(normalizedLetter qs a)^2) ≤ B) :
    numeratorMove ps rs qs ≤ chargedMove B ps rs := by
  have hs := numerator_delta ps rs qs
  have hr : (∑ a,(rawLetter ps a-rawLetter rs a)^2) = rawMove ps rs := by
    rw [Fintype.sum_option]
    change (Wild ps-Wild rs)^2+(∑ a,(Channel.X ps a-Channel.X rs a)^2) = rawMove ps rs
    unfold rawMove
    ring
  rw [hr] at hs
  change numeratorMove ps rs qs ≤
      2*rawMove ps rs+2*(∑ a,(normalizedLetter qs a)^2)*validMove ps rs at hs
  unfold chargedMove
  have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2))
    (sq_nonneg (Channel.Z ps-Channel.Z rs))
  unfold validMove at *
  linarith only [hs,hB]

theorem centered_energy_effect (m : Fin n → Probe.Law X) (p : X → Letter k)
    (qs : Fin n → Letter k) (hc : ∀ i, meanLetter (m i) p = qs i) :
    avg (tensor m) (fun x => numeratorEnergy (word p x) (List.ofFn qs)) ≤
      (∑ i,avg (tensor m) (fun x => avg (m i) (fun y =>
        numeratorMove (word p x) (word p (Function.update x i y)) (List.ofFn qs))))/2 := by
  have h := sum_le_sum (s:=(univ : Finset (Option (Fin k)))) (fun a _ =>
    centered_numerator_effect m (fun _ => p) qs hc a)
  rw [← avg_finite_sum,← sum_div, sum_comm] at h
  have he (i : Fin n) :
      (∑ a,effectAt m i (fun x => numerator (word p x) (List.ofFn qs) a)) =
      avg (tensor m) (fun x => avg (m i) (fun y =>
        numeratorMove (word p x) (word p (Function.update x i y)) (List.ofFn qs))) := by
    unfold effectAt numeratorMove
    rw [← avg_finite_sum]
    simp_rw [← avg_finite_sum]
  change avg (tensor m) (fun x => numeratorEnergy (word p x) (List.ofFn qs)) ≤
    (∑ i,∑ a,effectAt m i (fun x => numerator (word p x) (List.ofFn qs) a))/2 at h
  simp only [he] at h
  exact h

theorem move_word_at (p : X → Letter k) (x : Fin (n+1) → X) (i : Fin (n+1))
    (f : State k → ℝ) :
    E (word p x) f = E (p (x i)::word p (x ∘ i.succAbove)) f :=
  E_move_index (p ∘ x) i f

theorem updated_remainder (x : Fin (n+1) → X) (i : Fin (n+1)) (y : X) :
    Function.update x i y ∘ i.succAbove = x ∘ i.succAbove := by
  funext j
  exact Function.update_of_ne (i.succAbove_ne j) y x

theorem numerator_move_at (p : X → Letter k) (x : Fin (n+1) → X) (i : Fin (n+1))
    (y : X) (qs : List (Letter k)) :
    numeratorMove (word p x) (word p (Function.update x i y)) qs =
      numeratorMove (p (x i)::word p (x ∘ i.succAbove)) (p y::word p (x ∘ i.succAbove)) qs := by
  simp only [numeratorMove,numerator,rawLetter,Channel.Z]
  simp_rw [move_word_at p x i,move_word_at p (Function.update x i y) i,Function.update_self,updated_remainder]

theorem charged_head_average (μ : Probe.Law X) (p : X → Letter k)
    {t w B : ℝ} (hw : 0 ≤ w) (hB : 0 ≤ B)
    (ht : ∀ a, avg (iid μ (Fin n)) (fun x => (Channel.A (word p x) a)^2) ≤ t)
    (hs : ∀ a b,a≠b → avg (iid μ (Fin n)) (fun x => (Both (word p x) a b)^2) ≤ w)
    (r s : Letter k) :
    avg (iid μ (Fin n)) (fun x => chargedMove B (r::word p x) (s::word p x)) ≤
      (2*(2*t+3*(k:ℝ)^3*w)+2*B*(k:ℝ)*t)*normChange r s := by
  have h₁ := averaged_head_raw n μ p hw ht hs r s
  have h₂ := averaged_head_Z n μ p ht r s
  simp only [chargedMove,Probe.add,Probe.scale]
  have H₁ := mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤2)
  have H₂ := mul_le_mul_of_nonneg_left h₂ (show 0≤2*B by positivity)
  unfold rawMove validMove
  change 2*avg (iid μ (Fin n)) (fun x => rawMove (r::word p x) (s::word p x)) +
    2*B*avg (iid μ (Fin n)) (fun x => validMove (r::word p x) (s::word p x)) ≤ _
  change 2*avg (iid μ (Fin n)) (fun x => rawMove (r::word p x) (s::word p x)) ≤ _ at H₁
  change 2*B*avg (iid μ (Fin n)) (fun x => validMove (r::word p x) (s::word p x)) ≤ _ at H₂
  linarith only [H₁,H₂]

theorem charged_head_nonneg (B : ℝ) (hB : 0≤B) (ps rs : List (Letter k)) :
    0 ≤ chargedMove B ps rs := by
  unfold chargedMove rawMove validMove
  positivity

end Response.ERLower

#print axioms Response.ERLower.centered_energy_effect
#print axioms Response.ERLower.numerator_move_at
#print axioms Response.ERLower.charged_head_average

module

public import Response.ERLower.LowMoments
public import Response.ERLower.MissingState
@[expose] public section

/-! Exact exchange of two physical independent letter positions.
This is needed before applying a head-position derivative at an arbitrary
revealed index. No symmetry of the letter probabilities is assumed. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {k : ℕ}

def wildProb (p : Letter k) : ℝ := 1-∑ a,p.p a

theorem both_step_expansion (p q : Letter k) (f : State k → ℝ) (s : State k) :
    Channel.step p (Channel.step q f) s =
      wildProb p * wildProb q * f s +
      (∑ a,wildProb p*q.p a*f (s.erase a)) +
      (∑ a,wildProb q*p.p a*f (s.erase a)) +
      ∑ a,∑ b,p.p a*q.p b*f ((s.erase a).erase b) := by
  unfold Channel.step wildProb
  simp only [mul_add,mul_assoc,Finset.mul_sum,Finset.sum_add_distrib]
  have h (a : Fin k) : p.p a*((1-∑ a,q.p a)*f (s.erase a)) =
      (1-∑ a,q.p a)*(p.p a*f (s.erase a)) := by ring
  simp_rw [h]
  ring

theorem step_exchange (p q : Letter k) (f : State k → ℝ) :
    Channel.step p (Channel.step q f) = Channel.step q (Channel.step p f) := by
  funext s
  rw [both_step_expansion,both_step_expansion]
  have h : (∑ a,∑ b,p.p a*q.p b*f ((s.erase a).erase b)) =
      ∑ a,∑ b,q.p a*p.p b*f ((s.erase a).erase b) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    have e : (s.erase b).erase a = (s.erase a).erase b := by
      ext i
      simp [mem_erase,and_left_comm]
    rw [mul_comm (p.p b),e]
  rw [h]
  ring

theorem E_position_permutation {l r : List (Letter k)} (h : l.Perm r) (f : State k → ℝ) :
    E l f = E r f := by
  induction h generalizing f with
  | nil => rfl
  | cons x h ih => exact ih _
  | swap x y t =>
    simp only [E]
    rw [step_exchange]
  | trans _ _ ih₁ ih₂ => exact (ih₁ _).trans (ih₂ _)

theorem E_attach_at (p : Letter k) (l r : List (Letter k)) (f : State k → ℝ) :
    E (l++p::r) f = E (p::(l++r)) f :=
  E_position_permutation List.perm_middle f

variable {X : Type} [Fintype X]

def meanLetter (μ : Probe.Law X) (p : X → Letter k) : Letter k where
  p a := avg μ (fun x => (p x).p a)
  nn a := Probe.nonneg _ (fun x => (p x).nn a)
  sub := by
    rw [← avg_finite_sum]
    exact (Probe.mono _ (fun x => (p x).sub)).trans_eq (avg_const _ _)

theorem avg_step (μ : Probe.Law X) (p : X → Letter k) (f : State k → ℝ) (s : State k) :
    avg μ (fun x => Channel.step (p x) f s) = Channel.step (meanLetter μ p) f s := by
  unfold Channel.step
  rw [Probe.add,scale_right,avg_sub,avg_const,avg_finite_sum,avg_finite_sum]
  unfold meanLetter
  simp only [scale_right]

theorem E_general_sum (ps : List (Letter k)) (F : X → State k → ℝ) :
    E ps (fun s => ∑ x,F x s) = ∑ x,E ps (F x) := by
  have h (S : Finset X) : E ps (fun s => ∑ x ∈ S,F x s) = ∑ x ∈ S,E ps (F x) := by
    induction S using Finset.induction_on with
    | empty => simp [Channel.const]
    | @insert a S ha ih =>
      simp only [sum_insert ha,← ih]
      simpa using Channel.linear ps 1 1 (F a) (fun s => ∑ x ∈ S,F x s)
  exact h univ

theorem E_avg_commute (μ : Probe.Law X) (ps : List (Letter k)) (f : X → State k → ℝ) :
    E ps (fun s => avg μ (fun x => f x s)) = avg μ (fun x => E ps (f x)) := by
  unfold avg
  rw [E_general_sum]
  simp_rw [E_scale]

theorem E_replace_mean (μ : Probe.Law X) (p : X → Letter k) (l r : List (Letter k))
    (f : State k → ℝ) :
    avg μ (fun x => E (l++p x::r) f) = E (l++meanLetter μ p::r) f := by
  simp_rw [E_attach_at,E]
  rw [← E_avg_commute]
  simp_rw [avg_step]

end Response.ERLower

#print axioms Response.ERLower.E_replace_mean

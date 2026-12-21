module

public import Response.ER.Joint
@[expose] public section
open Finset Real Equiv Response.Regular
noncomputable section
namespace Response.ER.Profile
open Probe
variable {V D I C : Type} [Fintype V] [Fintype D] [Fintype I] [Fintype C]
    [DecidableEq V] [DecidableEq D] [DecidableEq I] [DecidableEq C]

def pairCount (v : I × Bool → V) (s : Finset (V → C × C)) (r : ℝ) :=
  shuffled v (fun w => ∑ a ∈ s, budget clash r (a ∘ w))

theorem extensions (g : V → D) (v : I × Bool → V) (s : Finset (V → C × C))
    (q : D → Probe.Law (C × C)) (p : Probe.Law (C × C))
    (hs : ∀ a ∈ s, Joint g a q)
    (hp : ∀ a ∈ s, Typical (I × Bool) p (histogram (a ∘ v)))
    (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    pairCount v s r ≤
      ((Fintype.card (I × Bool):ℝ)+1)^Fintype.card (C × C) *
        exp (lines g q + Fintype.card I * avg p (toll p t) + t*r) := by
  have he : pairCount v s r = ∑ a ∈ s, shuffled (a ∘ v) (budget clash r) := by
    unfold pairCount shuffled
    rw [sum_comm,sum_div]
    rfl
  rw [he]
  apply (sum_le_sum (fun a ha => clash_bound p (a ∘ v) (hp a ha) r ht)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (joint_count g q s hs) (by positivity)).trans
  rw [mul_left_comm,← exp_add,add_assoc]
end Response.ER.Profile

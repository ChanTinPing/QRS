module

public import CriticalQueryDelayedWindowCost
@[expose] public section

/-! Attach an ideal projected query after drawing the genuine fine
answer. Both full causal marginals are exact; the auxiliary coins do
not alter the evolution of the physical labels. -/
namespace JSP960.CriticalQuery.Predictable
open FixedSample
noncomputable section
variable {Z A : Type*} [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A]

def causalMaximalAttachment
    (K : List Z→FiniteLaw Z) (g : List Z→Z→A) (L : List A→FiniteLaw A) (a0 : A)
    (h : List (Z×A)) : FiniteLaw (Z×A) :=
  join (K (h.map Prod.fst)) (attachRawMark (K (h.map Prod.fst)) (g (h.map Prod.fst))
    (L (h.map Prod.snd)) a0)

theorem attached_true_path_exact
    (K : List Z→FiniteLaw Z) (g : List Z→Z→A) (L : List A→FiniteLaw A) (a0 : A)
    (h : List (Z×A)) (n : ℕ) :
    pushMass (mapPath Prod.fst n) (pathLaw (causalMaximalAttachment K g L a0) h n).mass =
      (pathLaw K (h.map Prod.fst) n).mass := by
  apply causal_mark_does_not_change_future_labels K
    (fun h=>attachRawMark (K (h.map Prod.fst)) (g (h.map Prod.fst)) (L (h.map Prod.snd)) a0)

omit [DecidableEq Z] in
theorem attached_ideal_path_exact
    (K : List Z→FiniteLaw Z) (g : List Z→Z→A) (L : List A→FiniteLaw A) (a0 : A)
    (h : List (Z×A)) (n : ℕ) :
    pushMass (mapPath Prod.snd n) (pathLaw (causalMaximalAttachment K g L a0) h n).mass =
      (pathLaw L (h.map Prod.snd) n).mass := by
  apply projected_adaptive_path _ _ Prod.snd _ h n
  intro s
  unfold causalMaximalAttachment
  rw [attached_raw_mark_marginal]

omit [DecidableEq Z] in
theorem attached_step_exact_mismatch
    (K : List Z→FiniteLaw Z) (g : List Z→Z→A) (L : List A→FiniteLaw A) (a0 : A)
    (h : List (Z×A)) :
    probability (causalMaximalAttachment K g L a0 h) (fun za=>g (h.map Prod.fst) za.1≠za.2)=
      halfMassL1 (mapLaw (K (h.map Prod.fst)) (g (h.map Prod.fst))) (L (h.map Prod.snd)) :=
  attached_raw_mark_mismatch _ _ _ _

#print axioms attached_true_path_exact
#print axioms attached_ideal_path_exact
end
end JSP960.CriticalQuery.Predictable

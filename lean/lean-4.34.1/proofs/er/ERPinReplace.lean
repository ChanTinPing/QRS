module

public import ERFreshTotal
public import Response.SATGraph.Smoothed
@[expose] public section

/-! Replace iid records one at a time. The test only pays for the
coordinates actually changed, independently of the size of its range. -/
noncomputable section
namespace Response.ERLower
open Equiv Finset Response.ER Response.ER.Probe Response.SATGraph
open scoped Classical

variable {X : Type} [Fintype X]

def recordCost (D : ℝ) {t : ℕ} (u v : Fin t → X) :=
  ∑ j, if u j = v j then 0 else D

omit [Fintype X] in
theorem cost_cons {t : ℕ} (D : ℝ) (x y : X) (u v : Fin t → X) :
    recordCost D (Fin.cons (α:=fun _ => X) x u) (Fin.cons (α:=fun _ => X) y v) =
      (if x=y then 0 else D) + recordCost D u v := by
  simp [recordCost,Fin.sum_univ_succ]

theorem iid_records (p q : Probe.Law X) {D δ : ℝ} (pos : 0 ≤ D)
    (step : ∀ f : X → ℝ, (∀ x y, f x ≤ f y + D) → avg p f ≤ avg q f + δ)
    {t : ℕ} (F : (Fin t → X) → ℝ) (short : ∀ u v, F u ≤ F v + recordCost D u v) :
    avg (iid p _) F ≤ avg (iid q _) F + t*δ := by
  induction t with
  | zero => simp [avg,iid]
  | succ t ih =>
    let g (x : X) (u : Fin t → X) := F (Fin.cons (α:=fun _ => X) x u)
    have tail (x) : avg (iid p _) (g x) ≤ avg (iid q _) (g x) + t*δ := by
      apply ih
      intro u v
      simpa only [cost_cons,ite_true,zero_add,g] using short
        (Fin.cons (α:=fun _ => X) x u) (Fin.cons (α:=fun _ => X) x v)
    have head := step (fun x => avg (iid q _) (g x)) (by
      intro x y
      have hh : ∀ u, g x u ≤ g y u + D := by
        intro u
        have h := short (Fin.cons (α:=fun _ => X) x u) (Fin.cons (α:=fun _ => X) y u)
        rw [cost_cons,show recordCost D u u = 0 by simp [recordCost],add_zero] at h
        exact h.trans (add_le_add le_rfl (by split <;> first | exact pos | exact le_rfl))
      have h := Probe.mono (iid q _) hh
      rwa [Probe.add,avg_const] at h)
    have h := Probe.mono p tail
    rw [Probe.add,avg_const] at h
    rw [iid_cons,iid_cons,Nat.cast_succ,add_mul,one_mul,add_comm ((t:ℝ)*δ),← add_assoc]
    exact h.trans (add_le_add head le_rfl)

end Response.ERLower

module

public import ERRequestOrder
public import Response.SATGraph.Processing
@[expose] public section

/-! Conditional shuffle law, with an ordinary uniform fallback. -/
noncomputable section
namespace Response.ERLower.PortPool
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open scoped Classical Topology

variable {m : ℕ} {A : Type}
variable (h : ℕ) (rev : A → A) (tag : Slots m → A) (a : Fin (m-h) → A)

def requestLaw : Probe.Law (Shuffle m) :=
  if _ : Nonempty (Extensions h rev tag a) then
    push (uniform (Extensions h rev tag a)) Subtype.val
  else uniform (Shuffle m)

theorem weight [Nonempty (Extensions h rev tag a)] (e : Shuffle m) :
    (requestLaw h rev tag a).w e =
      if fits h rev tag a e then (Fintype.card (Extensions h rev tag a) : ℝ)⁻¹ else 0 := by
  rw [requestLaw,dite_eq_left (by assumption)]
  simp only [push,SATGraph.mix,avg,Probe.uniform,atom]
  split
  next he =>
    rw [sum_eq_single (⟨e,he⟩ : Extensions h rev tag a)]
    · simp
    · intro y _ hne
      simp [show y.val ≠ e from fun hy => hne (Subtype.ext hy)]
    · simp
  next he =>
    apply sum_eq_zero
    intro y _
    have hn : y.val ≠ e := fun hy => he (hy ▸ y.property)
    simp [hn]

theorem request_symm : Symmetric (requestLaw h rev tag a) tag := by
  intro u v ht e
  by_cases hn : Nonempty (Extensions h rev tag a)
  · have eq : ∀ x, tag (Equiv.swap u v x) = tag x := by
      intro x
      by_cases hu : x = u
      · simp [hu,ht]
      by_cases hv : x = v
      · simp [hv,ht]
      rw [Equiv.swap_apply_of_ne_of_ne hu hv]
    rw [weight,weight]
    have iff : fits h rev tag a (Equiv.swap u v * e) ↔ fits h rev tag a e := by
      simp only [fits,Equiv.Perm.mul_apply,eq]
    simp only [iff]
  rw [requestLaw,dite_eq_right hn]
  rfl

theorem request_matched (hr : Function.Involutive rev)
    [Nonempty (Extensions h rev tag a)] : Matched (requestLaw h rev tag a) tag rev h := by
  intro e he
  apply fits_partner h rev tag a hr e
  by_contra hn
  exact he (by rw [weight,ite_eq_right hn])

end Response.ERLower.PortPool

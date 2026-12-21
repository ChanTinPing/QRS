module

public import RegularShort
@[expose] public section

/-! A deterministic starting matching for every admissible size. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit


private theorem base_exists (n d : ℕ) (h : Even (d*n)) :
    ∃ τ : socket n d → socket n d, Function.Involutive τ ∧ ∀ x, τ x ≠ x := by
  obtain ⟨k,hk⟩ := h
  let f : socket n d ≃ Fin k × Bool := Fintype.equivOfCardEq (by
    simp only [socket, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    rw [mul_comm n d,hk,mul_two])
  let flip (x : Fin k × Bool) : Fin k × Bool := (x.1,!x.2)
  refine ⟨fun x => f.symm (flip (f x)),?_,?_⟩
  · intro x
    simp [flip]
  · intro x he
    have e : (!(f x).2) = (f x).2 := by simpa [flip] using congrArg (fun y => (f y).2) he
    cases h : (f x).2 <;> simp [h] at e

def basePairing (d n : ℕ) : socket n d → socket n d :=
  if h : Even (d*n) then (base_exists n d h).choose else id

theorem base_pairs (d : ℕ) :
    ∀ᶠ n in admissible d, Function.Involutive (basePairing d n) ∧ ∀ i, basePairing d n i ≠ i := by
  have he : ∀ᶠ n in admissible d, Even (d*n) :=
    (eventually_principal.mpr (fun _ hn => hn) :
      ∀ᶠ n in 𝓟 {n | Even (d*n)}, Even (d*n)).filter_mono inf_le_right
  filter_upwards [he] with n hn
  rw [basePairing, dite_eq_left hn]
  exact (base_exists n d hn).choose_spec

#print axioms base_pairs
end Response.Regular.PairingLimit

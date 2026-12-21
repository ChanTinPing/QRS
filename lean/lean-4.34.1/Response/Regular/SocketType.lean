module

public import Response.ER.ExtensionPairs
@[expose] public section

open Real Filter Topology Response.ER Response.ER.Profile
noncomputable section
namespace Response.Regular
variable {V I A : Type} [Fintype V] [Fintype I] [Fintype A]
    [DecidableEq V] [DecidableEq I] [DecidableEq A]
variable {v : I × Bool → V} {d : ℕ}

omit [DecidableEq I] in
theorem regular_socket_sum (reg : ∀ x, histogram v x = d) (f : V → ℝ) :
    (∑ i, f (v i)) = (d:ℝ) * ∑ x, f x := by
  rw [by_groups v f]
  simp only [reg,← Finset.mul_sum]

omit [DecidableEq I] in
theorem regular_socket_card (reg : ∀ x, histogram v x = d) :
    (Fintype.card (I × Bool):ℝ) = (d:ℝ) * Fintype.card V := by
  simpa using regular_socket_sum reg (fun _ => 1)

omit [DecidableEq I] in
theorem regular_socket_type (reg : ∀ x, histogram v x = d) {a : V → A}
    {p : Probe.Law A} (ht : Typical V p (histogram a)) :
    Typical (I × Bool) p (histogram (a ∘ v)) := by
  intro b
  rw [regular_socket_card reg,mul_assoc,← ht b]
  simp only [hist_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Function.comp_apply]
  exact regular_socket_sum reg (fun x => if a x = b then 1 else 0)

omit [DecidableEq V] in
theorem homogeneous_joint {a : V → A} {p : Probe.Law A} (ht : Typical V p (histogram a)) :
    Joint (fun _ : V => ()) a (fun _ => p) := by
  intro i b
  cases i
  have e := ht b
  simp [hist_sum] at e ⊢
  exact e

omit [DecidableEq A] in
theorem homogeneous_lines (V : Type) [Fintype V] (p : Probe.Law A) :
    lines (fun _ : V => ()) (fun _ => p) = Fintype.card V * entropy p := by
  simpa [lines] using (by_groups (fun _ : V => ()) (fun _ => entropy p)).symm

end Response.Regular

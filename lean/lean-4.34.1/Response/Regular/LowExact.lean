module

public import Response.Regular.LowCosts
public import Response.Regular.LowInduced
@[expose] public section

open Real Finset Filter Topology Response.ER Response.ER.Profile
noncomputable section
namespace Response.Regular.Low
variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {p η : ℝ} (g : FixedInput C n p)

def exponent (l : Probe.Law (TwoWords C n)) :=
  entropy l - ((n+1:ℕ):ℝ)/2 * entropy (inducedLaw wordPorts l)

include g in
theorem exact_bound (lo : LowOverlap C n p η) (l : Probe.Law (TwoWords C n))
    (c : Coupling p l.w) (sym : ∀ a b, (inducedLaw wordPorts l).w (a,b) =
      (inducedLaw wordPorts l).w (b,a))
    (cut : ∀ i j : C, fiber centres l.w (some i,some j) ≤ η/((Fintype.card C:ℝ)-1)) :
    exponent l ≤ 2*rate (Fintype.card C) (n+1) p := by
  let H := fun a b => (inducedLaw wordPorts l).w (a,b)
  have law : PortLaw l.w wordPorts H := induced_ports wordPorts l
  have a := pair_cost g law l.total
  have b := port_cost g law l.total sym
  have eq : ent (Function.uncurry H) = entropy (inducedLaw wordPorts l) := rfl
  have eq' : ent l.w = entropy l := rfl
  rw [eq'] at a
  rw [eq] at b
  let D := ((n+1:ℕ):ℝ)/2
  have gap : D*(∑ i, ∑ j, cost (H i j) (reference p i j)) ≤
      ∑ x, cost (l.w x) (pairedLaw p x) := by
    by_contra! h
    have e := lo _ _ law l.nonneg c sym cut h.le
    have t : H = reference p := by
      funext i j
      apply mul_left_cancel₀ (show ((n+1:ℕ):ℝ) ≠ 0 by positivity)
      rw [← table_entry law,← table_entry (ref_ports g),e]
    have z (x : ℝ) : cost x x = 0 := by
      by_cases w : x = 0
      · simp [cost,w]
      simp [cost,div_self w]
    simp only [e,t,z,sum_const_zero,mul_zero,lt_self_iff_false] at h
  rw [a,b] at gap
  unfold exponent rate
  unfold D at gap
  linarith only [gap]

end Response.Regular.Low

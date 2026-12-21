module

public import Response.Regular.ComparisonLimit
@[expose] public section

noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p : ℝ}
variable {ν : TwoWords C d → ℝ} {H : Labels C → Labels C → ℝ}

theorem word_margins
    (fp : (1-Fintype.card C*p)*Z p (Fintype.card C) d = Y p (Fintype.card C) d)
    (hz : 0 < Z p (Fintype.card C) d)
    (law : PortLaw ν wordPorts H) (c : Coupling p ν) (i : Option C) :
    (∑ j, ∑ b, H (i,j) b) = portMass p i ∧
    (∑ j, ∑ b, H (j,i) b) = portMass p i := by
  let g := fun a : Option C => if a = i then (1:ℝ) else 0
  let f := fun x : Fin (d+1) → Option C => ∑ t, g (portPair x t).1
  have h := star_ports (C:=C) (d:=d) p (fun a _ => g a)
  change (∑ x, starLaw p x*f x) = _ at h
  rw [← good_sum p f] at h
  have e : (∑ a, ∑ b, headTable p d a b * g a) = portMass p i := by
    rw [Finset.sum_comm]
    simpa [g] using port_marginal fp hz i
  rw [e] at h
  obtain ⟨h₁,h₂⟩ := c (fun x => f x.val)
  have pos : ((d+1:ℕ):ℝ) ≠ 0 := by positivity
  have a := law (fun a _ => g a.1)
  have b := law (fun a _ => g a.2)
  change (∑ x, ν x*f x.1.val) = _ at a
  change (∑ x, ν x*f x.2.val) = _ at b
  rw [h₁,h] at a
  rw [h₂,h] at b
  have r := mul_left_cancel₀ pos a.symm
  have s := mul_left_cancel₀ pos b.symm
  rw [Fintype.sum_prod_type] at r s
  constructor
  · simpa [g,← Finset.sum_mul] using r
  · simpa [g,← Finset.sum_mul] using s

theorem hard_domination (law : PortLaw ν wordPorts H) (n : ∀ x, 0 ≤ ν x)
    (i j : C) :
    (∑ b, H (some i,some j) b) ≤ fiber centres ν (some i,some j) := by
  have pos : 0 < ((d+1:ℕ):ℝ) := by positivity
  have e := displacement ν centres wordMasks wordPorts H law
    (fun x t => paired_mask (x.1.val,x.2.val) t x.1.property x.2.property)
    pos (some i,some j)
  apply sub_nonpos.mp
  rw [← e]
  refine Finset.sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (n x) ?_
  refine div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun t _ => ?_) pos.le
  cases wordMasks x t with
  | mk a b =>
    cases a <;> cases b <;> simp [mask] <;> split <;> norm_num

end Response.Regular

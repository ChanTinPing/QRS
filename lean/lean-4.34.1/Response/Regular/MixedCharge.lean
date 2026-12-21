module

public import Response.Regular.ProfileRatios
public import Response.Regular.PortCentreUpper
public import Response.Regular.HeavyCost
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p : ℝ}
variable {ν : TwoWords C d → ℝ} {H : Labels C → Labels C → ℝ}

theorem mixed_charge (law : PortLaw ν wordPorts H) (pos : ∀ x, 0 ≤ ν x)
    (c : Coupling p ν) (hp : 0 < p) (hh : p ≤ 1/2) (small : Fintype.card C*p < 1)
    (fine : FineBalance (Fintype.card C) d p)
    (bl : Balanced (Fintype.card C) (d+1) p)
    (er : ∀ i, ∑ j, out H (i,j) = portMass p i)
    (ec : ∀ i, ∑ j, out H (j,i) = portMass p i)
    (sc : ScaleData C d p)
    (hl : 2*(log (1000000000:ℝ)+1) ≤ log (Fintype.card C))
    (dark : ¬ LightMixed (out H) (Fintype.card C)) :
    let k := (Fintype.card C:ℝ)
    let D := centreCost (fiber centres ν) (fiber (centres (d:=d)) (pairedLaw p))
    (1/10^12)*log k ≤ k*D/64 := by
  intro k D
  have hk := fine.large
  have h : 0 < (Fintype.card C:ℝ) := by linarith
  have hz := pos_of_mul_pos_right
    ((by norm_num : (0:ℝ)<1/2).trans_le sc.2.2.1) h.le
  obtain ⟨a,heavy⟩ : ∃ a, (1/10^7)/k < out H a := by
    by_contra! w
    exact dark ⟨fun i _ => w (i,none), fun i _ => w (none,i)⟩
  have move := port_centre_upper law pos c hz fine er ec a
  let r := fiber centres ν
  let y := fiber (centres (C:=C) (d:=d)) (pairedLaw p)
  have nr (i) : 0 ≤ r i := Finset.sum_nonneg (fun x _ => by split; exact pos x; exact le_rfl)
  have ny (i) : 0 < y i := lt_of_lt_of_le (by positivity) (centre_floor h bl hz i)
  have pb := port_bounds h bl
  have bound : y a ≤ 8/k^2 := by
    refine (paired_balance h bl hz a).2.2.trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (pb a.1) (pb a.2)
      (port_pos hp (by linarith) small a.2).le (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    unfold k
    ring
  have z : cost (r a) (y a) ≤ D :=
    Finset.single_le_sum (f:=fun i => cost (r i) (y i))
      (fun i _ => cost_nonneg (nr i) (ny i)) (Finset.mem_univ a)
  exact (heavy_cost h hl (ny a) bound heavy move).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left z h.le) (by norm_num))

end Response.Regular

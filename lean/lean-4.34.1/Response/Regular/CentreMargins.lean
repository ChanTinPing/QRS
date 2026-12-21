module

public import Response.Regular.CentreBounds
@[expose] public section

noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p : ℝ}
variable {ν : TwoWords C d → ℝ} {H : Labels C → Labels C → ℝ}

theorem centre_margins
    (hk : 0 < (Fintype.card C:ℝ)) (hd : 4*(Fintype.card C:ℝ) ≤ ((d+1:ℕ):ℝ))
    (fp : (1-Fintype.card C*p)*Z p (Fintype.card C) d = Y p (Fintype.card C) d)
    (hz : 0 < Z p (Fintype.card C) d)
    (bl : Balanced (Fintype.card C) (d+1) p)
    (law : PortLaw ν wordPorts H) (pos : ∀ x, 0 ≤ ν x) (c : Coupling p ν) :
    let r := fiber centres ν
    (∀ i, (∑ j, r (i,j)) ≤ 4/(Fintype.card C:ℝ)) ∧
    (∀ j, (∑ i, r (i,j)) ≤ 4/(Fintype.card C:ℝ)) := by
  intro r
  have e := centre_below_port law pos hd
  have m := word_margins fp hz law c
  have b := port_bounds hk bl
  constructor
  · intro i
    refine (Finset.sum_le_sum fun j _ => e (i,j)).trans ?_
    rw [← Finset.mul_sum]
    unfold out
    rw [(m i).1]
    exact le_trans (mul_le_mul_of_nonneg_left (b i) (by norm_num : (0:ℝ)≤2)) (le_of_eq (by ring))
  · intro j
    refine (Finset.sum_le_sum fun i _ => e (i,j)).trans ?_
    rw [← Finset.mul_sum]
    unfold out
    rw [(m j).2]
    exact le_trans (mul_le_mul_of_nonneg_left (b j) (by norm_num : (0:ℝ)≤2)) (le_of_eq (by ring))

theorem centre_floor
    (hk : 0 < (Fintype.card C:ℝ)) (bl : Balanced (Fintype.card C) (d+1) p)
    (hz : 0 < Z p (Fintype.card C) (d+1)) (a : Labels C) :
    1/(32*(Fintype.card C:ℝ)^2) ≤ fiber (centres (d:=d)) (pairedLaw p) a := by
  have x := paired_balance hk bl hz a
  rw [show 1/(32*(Fintype.card C:ℝ)^2) = (1/(16*(Fintype.card C:ℝ)^2))/2 by ring]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    ((x.1.trans x.2.1).trans_eq (mul_comm _ _))

end Response.Regular

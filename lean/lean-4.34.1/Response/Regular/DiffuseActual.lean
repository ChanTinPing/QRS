module

public import Response.Regular.NearOneKernel
public import Response.Regular.DiffuseInput
public import Response.Regular.HardOutSmall
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d n : ℕ} {p η : ℝ}
variable {ν : TwoWords C d → ℝ} {H : Labels C → Labels C → ℝ}

theorem diffuse_actual (hk : 10^15 ≤ (Fintype.card C:ℝ)) (hp : 0 < p)
    (small : Fintype.card C*p < 1) (bl : Balanced (Fintype.card C) n p)
    (law : PortLaw ν wordPorts H) (pos : ∀ x, 0 ≤ ν x)
    (tiny : η ≤ 1/10^13)
    (cut : ∀ i j, fiber centres ν (some i,some j) ≤ η/((Fintype.card C:ℝ)-1))
    (er : ∀ i, ∑ j, out H (i,j) = portMass p i)
    (ec : ∀ i, ∑ j, out H (j,i) = portMass p i) :
    let k := Fintype.card C
    let r := q p k
    1-1/10^9 ≤ r^2 ∧ (r/(1-p)^2)^2 ≤ 1+1/10^9 ∧
    diffuseTable (out H) k ∧ diffuseTable (pairPort (C:=C) p) k := by
  intro k r
  have kp : 0 < (k:ℝ) := by unfold k; linarith
  have hl : p < 1 := by nlinarith
  have qp : 0 < r := by unfold r q k; nlinarith
  obtain ⟨floor,up,l⟩ := near_one_kernel hk hp.le small (show r = 1-k*p^2 by rfl)
    (bl.2.1.2.trans (by norm_num))
  have low (i : Option C) (h : i ∈ hardSet C) : (1-1/10^9)/(k:ℝ) ≤ portMass p i := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact l
  have e : 2/(k:ℝ)*(2/(k:ℝ)) ≤ (1/10^12)/(k:ℝ) := by
    field_simp
    unfold k; linarith
  refine ⟨floor,up,⟨fun i h => (low i h).trans_eq (er i).symm,
    fun i h => (low i h).trans_eq (ec i).symm,
    hard_out_small law pos tiny (by linarith) cut⟩,?_,?_,?_⟩
  · intro i h
    simp only [pairPort,← Finset.mul_sum,port_unit qp.ne',mul_one]
    exact low i h
  · intro i h
    simp only [pairPort,← Finset.sum_mul,port_unit qp.ne',one_mul]
    exact low i h
  · intro i j _ _
    exact (mul_le_mul (port_bounds kp bl i) (port_bounds kp bl j) (port_pos hp hl small j).le
      (by positivity)).trans e

end Response.Regular

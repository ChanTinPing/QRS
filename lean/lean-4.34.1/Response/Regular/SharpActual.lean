module

public import Response.Regular.ProfileRatios
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {p η : ℝ} {d : ℕ}
variable {ν : TwoWords C d → ℝ} {H : Labels C → Labels C → ℝ}

theorem sharp_actual (law : PortLaw ν wordPorts H) (pos : ∀ x, 0 ≤ ν x)
    (tiny : η ≤ 1/10^22)
    (cut : ∀ i j, fiber centres ν (some i,some j) ≤ η/((Fintype.card C:ℝ)-1))
    (hp : 0 < p) (hh : p ≤ 1/2) (small : Fintype.card C*p < 1)
    (fine : FineBalance (Fintype.card C) d p)
    (bl : Balanced (Fintype.card C) (d+1) p)
    (er : ∀ i, ∑ j, out H (i,j) = portMass p i)
    (ec : ∀ i, ∑ j, out H (j,i) = portMass p i) :
    let k := Fintype.card C
    SharpMargins (out H) k ∧ SharpMargins (pairPort (C:=C) p) k ∧
      LightMixed (pairPort (C:=C) p) k := by
  intro k
  have hk := fine.large
  have kp : 0 < (Fintype.card C:ℝ) := by linarith
  have hl : p < 1 := by linarith
  have qp : 0 < q p (Fintype.card C) := by unfold q; nlinarith
  have low (i : Option C) (h : i ∈ hardSet C) :
      (1-1/10^20)/(Fintype.card C:ℝ) ≤ portMass p i := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact fine.hard
  have pb := port_bounds kp bl
  have e (i j : Option C) : pairPort p (i,j) ≤ (1/10^21)/(Fintype.card C:ℝ) := by
    refine (mul_le_mul (pb i) (pb j) (port_pos hp hl small j).le (by positivity)).trans ?_
    field_simp
    linarith only [hk]
  have u (i j : Option C) : pairPort p (i,j) ≤ (1/10^7)/(Fintype.card C:ℝ) :=
    (e i j).trans (div_le_div_of_nonneg_right (by norm_num) kp.le)
  refine ⟨⟨fun i h => (low i h).trans_eq (er i).symm,
    fun i h => (low i h).trans_eq (ec i).symm,?_⟩,⟨?_,?_,fun i j _ _ => e i j⟩,
    fun _ _ => u _ _,fun _ _ => u _ _⟩
  · intro i j hi hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hj
    refine (hard_out_le law pos _ (by simp [hardPair])).trans ((cut i j).trans ?_)
    unfold k
    rw [div_le_div_iff₀ (by linarith) kp]
    linarith only [hk,mul_le_mul_of_nonneg_right tiny kp.le]
  · intro i h
    simp only [pairPort,← Finset.mul_sum,port_unit qp.ne',mul_one]
    exact low i h
  · intro i h
    simp only [pairPort,← Finset.sum_mul,port_unit qp.ne',one_mul]
    exact low i h

end Response.Regular

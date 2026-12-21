module

public import Response.SAT.Scale
public import Response.SAT.BlindDirection
@[expose] public section

namespace Response.SAT.Blind
open MeasureTheory Finset Filter Set
open Response.SAT.Disk (std join)

noncomputable def jet (a : ℝ×ℝ) (s t : ℕ) :=
  ((s:ℝ)+2)*(s+1)*(1-a.1)^s*(1-a.2)^t

noncomputable def jetMeasureKernel (a b : ℝ×ℝ) (i : ℕ×ℕ) :=
  jet a i.1 i.2*jet b i.1 i.2/(((i.1:ℝ)+2)*(i.1+1))

theorem join_complement {u v : ℝ} :
    Disk.join u v=1-(1-u)*(1-v) := by unfold Disk.join; ring

theorem choose_double (s : ℕ) : (2:ℝ)*((s+2).choose 2:ℕ)=((s:ℝ)+2)*(s+1) := by
  have he := Nat.descFactorial_eq_factorial_mul_choose (s+2) 2
  have he' : (s+2).descFactorial 2=(s+2)*(s+1) := by
    simp [Nat.descFactorial_succ,mul_comm]
  rw [he'] at he
  exact_mod_cast (show 2*((s+2).choose 2)=(s+2)*(s+1) by simpa using he.symm)

theorem jet_kernel_sum {a b : ℝ×ℝ}
    (ha₁ : a.1∈Ioc (0:ℝ) 1) (ha₂ : a.2∈Ioc (0:ℝ) 1)
    (hb₁ : b.1∈Ioc (0:ℝ) 1) (hb₂ : b.2∈Ioc (0:ℝ) 1) :
    HasSum (jetMeasureKernel a b) (2*std a.1 a.2 b.1 b.2) := by
  let U := (1-a.1)*(1-b.1)
  let V := (1-a.2)*(1-b.2)
  have hu' : 0≤U := by unfold U; exact mul_nonneg (sub_nonneg.2 ha₁.2) (sub_nonneg.2 hb₁.2)
  have hv' : 0≤V := by unfold V; exact mul_nonneg (sub_nonneg.2 ha₂.2) (sub_nonneg.2 hb₂.2)
  have hu : ‖U‖<1 := by
    rw [Real.norm_of_nonneg hu']
    exact (mul_le_of_le_one_right (sub_nonneg.2 ha₁.2) (by linarith [hb₁.1])).trans_lt (by linarith [ha₁.1])
  have hv : ‖V‖<1 := by
    rw [Real.norm_of_nonneg hv']
    exact (mul_le_of_le_one_right (sub_nonneg.2 ha₂.2) (by linarith [hb₂.1])).trans_lt (by linarith [ha₂.1])
  have H := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hu).mul_left (2:ℝ)
  have G := hasSum_geometric_of_norm_lt_one hv
  have H' := H.mul G
    (H.summable.mul_of_nonneg G.summable
      (fun s=>by positivity)
      (fun t=>pow_nonneg hv' _))
  have hh : (2*(1/(1-U)^(2+1)))*(1-V)⁻¹=2*std a.1 a.2 b.1 b.2 := by
    rw [Response.SAT.Disk.std_eq,join_complement (u:=a.1),join_complement (u:=a.2)]
    change _=2*(1/((1-U)^3*(1-V)))
    simp only [div_eq_mul_inv,one_mul,mul_inv_rev]
    ring
  rw [←hh]
  apply H'.congr_fun
  rintro ⟨s,t⟩
  rw [←mul_assoc,choose_double s]
  unfold U V jetMeasureKernel jet
  rw [mul_pow,mul_pow]
  have h : ((s:ℝ)+2)*(s+1)≠0 := by positivity
  field_simp [h]

#print axioms jet_kernel_sum
end Response.SAT.Blind

module

public import BookPrivateCavityBFLForwardPinnedWalk
public import BookPrivateCavityLinkWalk
@[expose] public section

namespace JSP960.BookPrivateCavity

open scoped BigOperators

section
variable {R : Type*} [Fintype R]

private theorem symm_rank_one_mul (A : EucOp R) (hA : cavitySymmetric A)
    (u : EuclideanSpace ℝ R) {ell : ℝ} (huA : A u = ell • u) :
    A * averageProjection u = ell • averageProjection u ∧
    averageProjection u * A = ell • averageProjection u := by
  constructor
  · ext x : 1
    change A (averageProjection u x) = ell • averageProjection u x
    simp only [averageProjection_apply, map_smul, huA, smul_smul]
    rw [mul_comm (inner ℝ u x) ell]

  · ext x : 1
    have h : (inner ℝ u (A x) : ℝ) = ell*inner ℝ u x := by
      rw [hA u x,huA,real_inner_smul_left]
    change averageProjection u (A x) = ell • averageProjection u x
    simp only [averageProjection_apply, h, smul_smul]


private theorem rank_one_idem (u : EuclideanSpace ℝ R) (hu : ‖u‖=1) :
    averageProjection u * averageProjection u = averageProjection u := by
  ext x : 1
  have hU : (inner ℝ u u : ℝ)=1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  change averageProjection u (averageProjection u x) = averageProjection u x
  simp only [averageProjection_apply, real_inner_smul_right, hU, mul_one]

theorem split_eigenmode_power (A : EucOp R) (hA : cavitySymmetric A)
    (u : EuclideanSpace ℝ R) (hu : ‖u‖=1) {ell : ℝ} (huA : A u = ell • u)
    (k : ℕ) :
    A^(k+1) = ell^(k+1) • averageProjection u + (A-ell • averageProjection u)^(k+1) := by
  have hsMul (a : ℝ) (C D : EucOp R) : (a • C) * D = a • (C*D) := by
    ext z : 1
    rfl
  have hmSul (a : ℝ) (C D : EucOp R) : C * (a • D) = a • (C*D) := by
    ext z : 1
    exact map_smul C a (D z)
  let P := averageProjection u
  let B := A-ell • P
  have hP : P*P=P := rank_one_idem u hu
  have hAP : A*P=ell•P := (symm_rank_one_mul A hA u huA).1
  have hPA : P*A=ell•P := (symm_rank_one_mul A hA u huA).2
  have hbP : B*P=0 := by simp [B,sub_mul,hAP,hsMul,hP]
  have hPb : P*B=0 := by simp [B,mul_sub,hPA,hmSul,hP]
  have hAb : A=ell•P+B := by dsimp [B]; abel
  change A^(k+1)=ell^(k+1)•P+B^(k+1)
  induction k with
  | zero => simpa using hAb
  | succ k ih =>
    have hPB : P * B^(k+1) = 0 := by
      rw [pow_succ',← mul_assoc,hPb,zero_mul]
    calc
      _ = A*(ell^(k+1)•P+B^(k+1)) := by rw [pow_succ',ih]
      _ = ell^(k+1+1)•P+B^(k+1+1) := by
        conv_lhs => rw [hAb]
        simp only [add_mul,mul_add,hsMul,hmSul,hP,hbP,hPB,add_zero,
          smul_smul]
        rw [pow_succ' ell (k+1),pow_succ' B (k+1)]
        simp [mul_comm ell]
        ext z : 1
        simp

theorem euc_link_power_bilinear (A : EucOp R) (hA : cavitySymmetric A)
    (u x y : EuclideanSpace ℝ R) (hu : ‖u‖=1) {ell β : ℝ}
    (huA : A u = ell • u) (hB : ‖A-ell • averageProjection u‖ ≤ β)
    (k : ℕ) :
    |(inner ℝ x ((A^(k+1)) y) : ℝ) -
      ell^(k+1)*(inner ℝ u x:ℝ)*(inner ℝ u y:ℝ)| ≤ β^(k+1)*‖x‖*‖y‖ := by
  rw [split_eigenmode_power A hA u hu huA k]
  change |(inner ℝ x (ell^(k+1) • averageProjection u y + ((A-ell • averageProjection u)^(k+1)) y) : ℝ) - ell^(k+1)*(inner ℝ u x:ℝ)*(inner ℝ u y:ℝ)| ≤ _
  simp only [averageProjection_apply, inner_add_right, real_inner_smul_right]

  have he : (inner ℝ x u : ℝ) = inner ℝ u x := real_inner_comm u x
  rw [he, show ell^(k+1)*((inner ℝ u y:ℝ)*(inner ℝ u x:ℝ)) +
      (inner ℝ x (((A-ell • averageProjection u)^(k+1)) y):ℝ) -
      ell^(k+1)*(inner ℝ u x:ℝ)*(inner ℝ u y:ℝ) =
      (inner ℝ x (((A-ell • averageProjection u)^(k+1)) y):ℝ) by ring]
  rw [← Real.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans ?_
  let B := A-ell • averageProjection u
  have hq : ‖B^(k+1)‖ ≤ β^(k+1) :=
    (norm_pow_le' B (Nat.succ_pos _)).trans (pow_le_pow_left₀ (norm_nonneg _) hB _)
  have hh := (B^(k+1)).le_opNorm y
  have hg := mul_le_mul_of_nonneg_right hq (norm_nonneg y)
  exact (mul_le_mul_of_nonneg_left (hh.trans hg) (norm_nonneg x)).trans_eq (by ring)

end
end JSP960.BookPrivateCavity


namespace JSP960.BookPrivateCavity
open scoped BigOperators

section
variable {R : Type*} [Fintype R] [DecidableEq R]

noncomputable def linkGate (S : Finset R) : EuclideanSpace ℝ R :=
  ∑ j ∈ S, EuclideanSpace.single j 1

theorem linkGate_apply (S : Finset R) (i : R) :
    linkGate S i = if i ∈ S then 1 else 0 := by
  unfold linkGate
  have hEval (v : EuclideanSpace ℝ R) : (inner ℝ (EuclideanSpace.single i (1:ℝ)) v : ℝ) = v i := by rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [← hEval (∑ j ∈ S, EuclideanSpace.single j 1),inner_sum]
  simp_rw [hEval]
  simp only [PiLp.single_apply]
  by_cases h : i ∈ S
  · rw [ite_eq_left h,Finset.sum_eq_single i]
    · simp
    · intro j hj hne
      simp [Ne.symm hne]
    · simp [h]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro j hj
    have he : i ≠ j := fun hh => h (hh.symm ▸ hj)
    simp [he]

theorem linkGate_norm (S : Finset R) : ‖linkGate S‖ = Real.sqrt S.card := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [linkGate_apply,Real.norm_eq_abs]
  have hc (i : R) : |if i ∈ S then (1:ℝ) else 0|^2 = if i ∈ S then 1 else 0 := by
    by_cases h : i ∈ S <;> simp [h]
  simp only [hc,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem inner_linkGate (u : EuclideanSpace ℝ R) (S : Finset R) :
    (inner ℝ u (linkGate S):ℝ) = ∑ j ∈ S, u j := by
  unfold linkGate
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [real_inner_comm, EuclideanSpace.inner_single_left, map_one, one_mul]


variable (adj : R → R → Prop) [DecidableRel adj]

theorem gate_to_pin_normalized_entry (A : EucOp R) (hA : cavitySymmetric A)
    (u : EuclideanSpace ℝ R) (hu : ‖u‖=1) {ell beta q : ℝ}
    (huA : A u = ell • u) (hBeta : ‖A-ell•averageProjection u‖≤beta)
    (hEntry : ∀ i j, A (EuclideanSpace.single j 1) i = if adj i j then q else 0)
    (S : Finset R) (v : R) (k : ℕ) :
    |q^(k+1)*(∑ j∈S,(closedWalkCone adj (k+1) v j:ℝ)) -
      ell^(k+1)*u v*(∑ j∈S,u j)| ≤ beta^(k+1)*Real.sqrt S.card := by
  have hh := euc_link_power_bilinear A hA u (EuclideanSpace.single v 1)
    (linkGate S) hu huA hBeta k
  rw [inner_linkGate,linkGate_norm,PiLp.norm_single] at hh
  norm_num only [norm_one,mul_one] at hh
  rw [real_inner_comm (EuclideanSpace.single v 1) u] at hh
  simp only [EuclideanSpace.inner_single_left,map_one,one_mul] at hh
  have he : (inner ℝ (EuclideanSpace.single v (1:ℝ)) ((A^(k+1)) (linkGate S)):ℝ) =
      q^(k+1)*(∑ j∈S,(closedWalkCone adj (k+1) v j:ℝ)) := by
    simp only [linkGate,map_sum,inner_sum,EuclideanSpace.inner_single_left,map_one,
      one_mul,eucPow_walk adj A q hEntry,Finset.mul_sum]

  rw [EuclideanSpace.inner_single_left, map_one, one_mul] at he
  rw [he] at hh
  exact hh

end
end JSP960.BookPrivateCavity


namespace JSP960.BookPrivateCavity
open scoped BigOperators

section
variable {R : Type*} [Fintype R] [DecidableEq R]
variable (adj : R → R → Prop) [DecidableRel adj]

theorem gate_walk_count_le_row_power (S : Finset R) (Delta : ℕ)
    (hrow : ∀ i, (Finset.univ.filter (adj i)).card ≤ Delta)
    (k : ℕ) (v : R) :
    (∑ j∈S,closedWalkCone adj k v j) ≤ Delta^k := by
  induction k generalizing v with
  | zero =>
    simp only [closedWalkCone,pow_zero]
    by_cases hv : v ∈ S
    · rw [Finset.sum_eq_single v]
      · simp
      · intro j hj hne
        simp [Ne.symm hne]
      · simp [hv]
    · have hZ : (∑ j∈S, if v=j then 1 else 0)=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hne : v ≠ j := fun h => hv (h.symm ▸ hj)
        simp [hne]
      rw [hZ]
      omega
  | succ k ih =>
    simp only [closedWalkCone]
    rw [Finset.sum_comm]
    have he (i : R) : (∑ j∈S, if adj v i then closedWalkCone adj k i j else 0) =
        if adj v i then (∑ j∈S,closedWalkCone adj k i j) else 0 := by
      by_cases h : adj v i <;> simp [h]
    simp_rw [he]
    rw [← Finset.sum_filter]
    calc
      _ ≤ ∑ _ ∈ (Finset.univ.filter (adj v)), Delta^k := Finset.sum_le_sum fun i _ => ih i
      _ = (Finset.univ.filter (adj v)).card * Delta^k := by simp
      _ ≤ Delta^(k+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (hrow v)

end
end JSP960.BookPrivateCavity


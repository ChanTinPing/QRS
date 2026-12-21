module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostVectorInnovation
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

def degreeGateVectorCenter {V : Type*} [Fintype V] (z : V→ℝ) (v : V) : ℝ :=
  z v-(∑ v,z v)/(Fintype.card V:ℝ)

theorem degree_gate_vector_center_energy_le {V : Type*} [Fintype V] (z : V→ℝ) :
    degreeGateVectorSq (degreeGateVectorCenter z)≤degreeGateVectorSq z := by
  classical
  by_cases h : Nonempty V
  · let m := (∑ v,z v)/(Fintype.card V:ℝ)
    have hh : (Fintype.card V:ℝ)≠0 := Nat.cast_ne_zero.mpr ((Fintype.card_pos_iff.mpr h).ne')
    have hS : (∑ v,z v)=(Fintype.card V:ℝ)*m := by dsimp [m]; field_simp
    have H : degreeGateVectorSq (degreeGateVectorCenter z)=degreeGateVectorSq z-(Fintype.card V:ℝ)*m^2 := by
      unfold degreeGateVectorSq degreeGateVectorCenter
      change (∑ v,(z v-m)^2)=(∑ v,(z v)^2)-(Fintype.card V:ℝ)*m^2
      simp_rw [show ∀ v,(z v-m)^2=(z v)^2-2*m*z v+m^2 from fun v=>by ring]
      rw [sum_add_distrib,sum_sub_distrib,←mul_sum,hS,sum_const,nsmul_eq_mul,card_univ]
      ring
    rw [H]
    exact sub_le_self _ (by positivity)
  · letI : IsEmpty V := not_nonempty_iff.mp h
    simp [degreeGateVectorSq]

theorem degree_gate_vector_sq_le_l1_sq {V : Type*} [Fintype V] (z : V→ℝ) :
    degreeGateVectorSq z≤(∑ v,|z v|)^2 := by
  unfold degreeGateVectorSq
  have h (v : V) : (z v)^2≤|z v| *(∑ i,|z i|) := by
    rw [←sq_abs (z v),pow_two]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact single_le_sum (f:=fun i : V=>|z i|) (fun _ _=>abs_nonneg _) (mem_univ v)
  exact (sum_le_sum (fun v _=>h v)).trans_eq (by rw [←sum_mul,pow_two])

theorem degree_gate_vertex_jump_center_bound (N : ℕ) (A : Finset (ℕ×ℕ))
    (f : ℕ×ℕ→ℝ) (L : ℝ) (_hL : 0≤L)
    (h : (∑ e∈A,|f e|)≤L) :
    degreeGateVectorSq (degreeGateVectorCenter (fun v : Fin N=>∑ e∈degreeGateVertexInventory A v.val,f e))≤4*L^2 := by
  let U := fun v : Fin N=>∑ e∈degreeGateVertexInventory A v.val,f e
  have hSum : (∑ v,|U v|)≤2*L := by
    have H := sum_le_sum (fun v (_ : v∈(univ:Finset (Fin N)))=>
      abs_sum_le_sum_abs f (degreeGateVertexInventory A v.val))
    refine H.trans ?_
    unfold degreeGateVertexInventory
    simp_rw [sum_filter]
    rw [sum_comm]
    have hCard (e : ℕ×ℕ) : (∑ v : Fin N,if e.1=v.val ∨ e.2=v.val then (1:ℝ) else 0)≤2 := by
      let I : Finset (Fin N) := univ.filter (fun v : Fin N=>e.1=v.val ∨ e.2=v.val)
      have hSub : I.image Fin.val⊆{e.1,e.2} := by
        intro x hx
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
        simpa only [mem_insert,mem_singleton,eq_comm] using (mem_filter.mp hv).2
      have hCd : I.card≤2 := by
        rw [←card_image_of_injective I Fin.val_injective]
        exact (card_le_card hSub).trans ((card_insert_le (a:=e.1) (s:={e.2})).trans (by simp))
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast hCd
    have hMul (e : ℕ×ℕ) : (∑ v : Fin N,if e.1=v.val ∨ e.2=v.val then |f e| else 0)≤2*|f e| := by
      have hEq (v : Fin N) : (if e.1=v.val ∨ e.2=v.val then |f e| else 0)=
          (if e.1=v.val ∨ e.2=v.val then (1:ℝ) else 0)*|f e| := by split_ifs <;> simp
      simp_rw [hEq]
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (hCard e) (abs_nonneg _)
    exact (sum_le_sum (fun e _=>hMul e)).trans (by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left h (by norm_num))
  have H := (degree_gate_vector_center_energy_le U).trans (degree_gate_vector_sq_le_l1_sq U)
  exact (H.trans (pow_le_pow_left₀ (sum_nonneg fun _ _=>abs_nonneg _) hSum 2)).trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

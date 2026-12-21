module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedExchange
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedNonlinearSource
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_signed_mixed_first_row {Q T : Type*} (A : Finset Q) (H : Finset T)
    (k v l r u w y : Q→T→ℝ) (a h B D K M N m : ℝ)
    (ha : 0≤a) (hh : 0<h) (hB : 0≤B) (hD : 0≤D) (hm : 0≤m)
    (hk : ∀ q∈A,∀ t∈H,0≤k q t ∧ a*k q t≤1)
    (hv : ∀ q∈A,∀ t∈H,|v q t|≤B ∧ |v q t-1|≤D)
    (hK : ∀ q∈A,∑ t∈H,k q t≤K)
    (hl : ∀ q∈A,∑ t∈H,|l q t|≤M) (hr : ∀ q∈A,∑ t∈H,|r q t|≤M)
    (hlp : ∀ q∈A,∀ t∈H,|l q t|≤m) (hrp : ∀ q∈A,∀ t∈H,|r q t|≤m)
    (hu : ∀ q∈A,∑ t∈H,|u q t|≤N) (hw : ∀ q∈A,∑ t∈H,|w q t|≤N)
    (hy : ∀ q∈A,∑ t∈H,|y q t|≤N) :
    let lin := fun t=>∑ q∈A,(l q t+r q t)
    let raw := fun t=>∑ q∈A,(v q t*((1-a*k q t)*(l q t+r q t+u q t+w q t+y q t)-k q t))
    (∑ t∈H,|(lin t-raw t)/h|) ≤ ((A.card:ℝ)/h)*(2*D*M+2*m*a*B*K+3*B*N+B*K) := by
  intro lin raw
  let b := fun q t=>(1-a*k q t)*v q t
  let F := fun q t=> -(v q t*k q t)
  let R := fun q t=>(b q t-1)*(l q t+r q t)+b q t*(u q t+w q t+y q t)+F q t
  have hF (q : Q) (hq : q∈A) : ∑ t∈H,|F q t|≤ B*K := by
    simp only [F,abs_neg]
    exact degree_gate_signed_first_source H (v q) (k q) B K hB (fun t ht=>(hv q hq t ht).1)
      (fun t ht=>(hk q hq t ht).1) (hK q hq)
  have hR (q : Q) (hq : q∈A) : ∑ t∈H,|R q t|≤2*D*M+2*m*a*B*K+3*B*N+B*K :=
    degree_gate_signed_mixed_residual H (b q) (k q) (v q) (l q) (r q) (u q) (w q) (y q) (F q)
      a B D K M N m _ ha hB hD hm (fun t _=>rfl) (hk q hq) (hv q hq) (hK q hq)
      (hl q hq) (hr q hq) (hlp q hq) (hrp q hq) (hu q hq) (hw q hq) (hy q hq) (hF q hq)
  have hRsum := degree_gate_mixed_resource_sum_exchange A H R h _ hh hR
  have heq (t : T) : (∑ q∈A,R q t)=raw t-lin t := by
    unfold raw lin
    rw [←Finset.sum_sub_distrib]
    exact sum_congr rfl fun q _=>by dsimp [R,b,F]; ring
  simp_rw [heq,abs_div,abs_sub_comm,abs_of_nonneg hh.le] at hRsum
  simp_rw [abs_div,abs_of_nonneg hh.le]
  exact hRsum.trans_eq (by ring)

theorem degree_gate_signed_mixed_first_incidence {T : Type*} (A : Finset T)
    (k v l r u w : T→ℝ) (a h B K M N : ℝ) (ha : 0≤a) (hh : 0<h) (hB : 0≤B)
    (hk : ∀ t∈A,0≤k t ∧ a*k t≤1)
    (hv : ∀ t∈A,|v t|≤B) (hK : ∑ t∈A,k t≤K)
    (hl : ∑ t∈A,|l t|≤M) (hr : ∑ t∈A,|r t|≤M)
    (hu : ∑ t∈A,|u t|≤N) (hw : ∑ t∈A,|w t|≤N) :
    ∑ t∈A,|v t*((1-a*k t)*(l t+r t+u t+w t)-k t)/h| ≤ (B/h)*(2*M+2*N+K) := by
  simp_rw [abs_div,abs_of_nonneg hh.le]
  rw [←Finset.sum_div]
  have hp (t : T) (ht : t∈A) :
      |v t*((1-a*k t)*(l t+r t+u t+w t)-k t)|≤B*(|l t|+|r t|+|u t|+|w t|+k t) := by
    obtain ⟨h₀,h₁⟩ := hk t ht
    rw [abs_mul]
    refine mul_le_mul (hv t ht) ((abs_sub _ _).trans ?_) (abs_nonneg _) hB
    rw [abs_of_nonneg h₀,abs_mul,abs_of_nonneg (sub_nonneg.mpr h₁)]
    refine add_le_add_right ((mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (mul_nonneg ha h₀))).trans ?_) _
    exact (abs_add_le _ _).trans (add_le_add_right
      ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)) _)
  refine ((div_le_div_of_nonneg_right (sum_le_sum hp) hh.le).trans ?_)
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (add_le_add hl hr) hu) hw) hK) hB) hh.le).trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

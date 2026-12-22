module

public import CriticalQueryActualLateNativeTrueSpliceTVRow
public import CriticalQueryReferenceVetoWeight
@[expose] public section

/-! A two-replica hidden test can leave fully visible constraints in
the reference law, rather than charging them as hidden dependence. -/
namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section

def nativeVetoNormalizedLaw {X : Type*} [Fintype X] (P : FiniteLaw X) (A : X→Prop)
    (h : 0<eventProb P A) : FiniteLaw X where
  mass := tiltedMass P (vetoWeight A)
  nonneg x := by
    apply tiltedMass_nonneg _ _ (fun _=>by unfold vetoWeight; split <;> norm_num) _ x
    rw [mean_vetoWeight]; exact h
  total := by
    apply tiltedMass_sum
    rw [mean_vetoWeight]; exact h.ne'

theorem native_veto_mean_of_supported {X : Type*} [Fintype X] (P : FiniteLaw X) (A : X→Prop)
    (h : 0<eventProb P A) (w : X→ℝ) (hw : ∀ x,¬A x→w x=0) :
    mean (nativeVetoNormalizedLaw P A h) w=mean P w/eventProb P A := by
  classical
  unfold mean
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  change tiltedMass P (vetoWeight A) x*w x=P.mass x*w x/eventProb P A
  unfold tiltedMass
  rw [mean_vetoWeight]
  by_cases hx : A x
  · unfold vetoWeight
    simp only [hx,ite_true,mul_one]
    ring
  · rw [hw x hx]
    simp

set_option maxHeartbeats 1900000 in
theorem native_masked_conditioning_two_replicas
    {X Y : Type*} [Fintype X] [Fintype Y] (P : FiniteLaw X) (Q : FiniteLaw Y)
    (ok : X→Y→Bool) (A : X→Prop)
    (hA : 0<eventProb P A) (hμ : 0<oneReplica P Q ok)
    (hSup : ∀ x y,ok x y=true→A x)
    (E : ℝ) (h₂ : twoReplicas P Q ok*eventProb P A≤(oneReplica P Q ok)^2+E) :
    EventTVBound (tiltedMass P (completion Q ok)) (nativeVetoNormalizedLaw P A hA).mass
      (√(E/(oneReplica P Q ok)^2)/2) := by
  classical
  let L := nativeVetoNormalizedLaw P A hA
  let w := completion Q ok
  let μ := oneReplica P Q ok
  let p := eventProb P A
  let δ := E/μ^2
  have hS x (hx : ¬A x) : w x=0 := by
    unfold w completion
    apply sum_eq_zero
    intro y _
    apply ite_eq_right
    exact fun hy=>hx (hSup x y hy)
  have hS₂ x (hx : ¬A x) : (w x)^2=0 := by rw [hS x hx]; norm_num
  have hμ' : oneReplica L Q ok=μ/p := native_veto_mean_of_supported P A hA w hS
  have hμ0 : 0<oneReplica L Q ok := by rw [hμ']; exact div_pos hμ hA
  have hM₂ : twoReplicas L Q ok=twoReplicas P Q ok/p := by
    rw [twoReplicas_eq_secondMoment,twoReplicas_eq_secondMoment]
    exact native_veto_mean_of_supported P A hA (fun x=>(w x)^2) hS₂
  have h₂' : twoReplicas L Q ok≤(1+δ)*(oneReplica L Q ok)^2 := by
    rw [hM₂,hμ']
    have hm : μ≠0 := hμ.ne'
    have hp : p≠0 := hA.ne'
    have he : (1+δ)*(μ/p)^2=(μ^2+E)/p^2 := by
      unfold δ
      field_simp [hm,hp]
    rw [he]
    apply (div_le_div_iff₀ hA (sq_pos_of_pos hA)).mpr
    have h := mul_le_mul_of_nonneg_right h₂ hA.le
    convert h using 1; ring
  have hE := eventTVBound_of_twoReplicas L Q ok δ hμ0 h₂'
  have hL : tiltedMass L w=tiltedMass P w := by
    funext x
    change L.mass x*w x/(oneReplica L Q ok)=P.mass x*w x/μ
    rw [hμ']
    change tiltedMass P (vetoWeight A) x*w x/(μ/p)=_
    unfold tiltedMass
    rw [mean_vetoWeight]
    change P.mass x*vetoWeight A x/p*w x/(μ/p)=_
    by_cases hx : A x
    · unfold vetoWeight
      simp only [hx,ite_true,mul_one]
      field_simp [show p≠0 from hA.ne', show μ≠0 from hμ.ne']
    · rw [hS x hx]
      simp
  rw [show completion Q ok=w from rfl,hL] at hE
  exact hE

#print axioms native_masked_conditioning_two_replicas
end
end JSP960.CriticalQuery.Reference

module

public import CriticalQueryTrueResidualForestUniformPairMoments
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem uniform_face_centered_moments (q : FiniteLaw (Finset V)) (S : Finset V)
    (hS : 0<uniformFaceMass q S) (f : Finset V→ℝ) (u : ℝ) :
    uniformFaceMoment q S (fun T=>f T-u)=uniformFaceMoment q S f-u ∧
      uniformFaceMoment q S (fun T=>(f T-u)^2)=
        uniformFaceMoment q S (fun T=>(f T)^2)-2*u*uniformFaceMoment q S f+u^2 := by
  have hc (d : ℝ) : uniformFaceMoment q S (fun _=>d)=d := by
    simpa only [mul_one,uniform_face_moment_one q S hS] using uniform_face_moment_smul q S d (fun _=>1)
  constructor
  · rw [uniform_face_moment_sub,hc]
  · have he (T : Finset V) : (f T-u)^2=(f T)^2-(2*u)*f T+u^2 := by ring
    simp only [he,uniform_face_moment_add,uniform_face_moment_sub,uniform_face_moment_smul,hc]

theorem uniform_face_first_step_variance (q : FiniteLaw (Finset V)) (m : ℕ)
    (hr : ∀ T,0<q.mass T→T.card=m) (S : Finset V)
    (hm : S.card+1<m) (hS : 0<uniformFaceMass q S)
    (hNeg : uniformFaceNegative q m S) (f : Finset V→ℝ) :
    (((m-S.card:ℕ):ℝ)-1)*uniformFaceVariance q S f≤
      ((m-S.card:ℕ):ℝ)*
      ∑ x,uniformFaceStepMass q m S x*uniformFaceVariance q (insert x.val S) f := by
  classical
  let k := ((m-S.card:ℕ):ℝ)
  let l := ((m-(S.card+1):ℕ):ℝ)
  let z := fun T=>f T-uniformFaceMoment q S f
  let g := fun x : UniformFaceSites q S=>uniformFaceMoment q (insert x.val S) z
  let p := uniformFaceStepMass q m S
  let P := uniformFacePairStep q m S
  let v := ∑ x,p x*(g x)^2
  let L := uniformFacePresentSum q S g
  let M := uniformFaceMoment q S
  have hk : 0<k := by unfold k; exact_mod_cast Nat.sub_pos_of_lt (by omega : S.card<m)
  have hl : 0<l := by unfold l; exact_mod_cast Nat.sub_pos_of_lt hm
  have hZ : M z=0 := by
    unfold M z
    rw [(uniform_face_centered_moments q S hS f _).1,sub_self]
  have hVar : M (fun T=>(z T)^2)=uniformFaceVariance q S f := by
    unfold M z uniformFaceVariance
    rw [(uniform_face_centered_moments q S hS f _).2]
    ring
  have hG : forestLinkMean p g=0 := by
    unfold forestLinkMean p g
    rw [uniform_face_moment_tower q m hr S (by omega) hS]
    exact hZ
  have hCross : M (fun T=>z T*L T)=k*v := by
    have h := uniform_face_weighted_first q m S (by omega) hS g z
    change (∑ x,p x*g x*g x)=M (fun T=>L T*z T)/k at h
    have hA : (∑ x,p x*g x*g x)=v := by
      unfold v
      exact sum_congr rfl (fun _ _=>by ring)
    rw [hA,show (fun T=>L T*z T)=(fun T=>z T*L T) from funext (fun _=>mul_comm _ _)] at h
    exact ((eq_div_iff hk.ne').mp h).symm.trans (mul_comm _ _)
  have hSpr (x : UniformFaceSites q S) : 0<uniformFaceMass q (insert x.val S) :=
    ((uniform_face_link_support_mem q S _).mp x.property).2
  have hLv : M (uniformFacePresentSum q S (fun x=>(g x)^2))=k*v := by
    have h := uniform_face_weighted_first q m S (by omega) hS (fun x=>(g x)^2) (fun _=>1)
    have he (x : UniformFaceSites q S) : uniformFaceMoment q (insert x.val S) (fun _=>1)=1 :=
      uniform_face_moment_one q _ (hSpr x)
    simp only [he,mul_one] at h
    change v=M (uniformFacePresentSum q S (fun x=>(g x)^2))/k at h
    exact ((eq_div_iff hk.ne').mp h).symm.trans (mul_comm _ _)
  have hN := hNeg g
  change (∑ x,p x*g x*forestLinkApply P g x)≤(forestLinkMean p g)^2 at hN
  rw [hG,zero_pow (by decide : (2:ℕ)≠0)] at hN
  have hPair : (∑ x,∑ y,p x*P x y*g x*g y)≤0 := by
    refine Eq.trans_le ?_ hN
    apply sum_congr rfl
    intro x _
    unfold forestLinkApply
    rw [mul_sum]
    exact sum_congr rfl (fun _ _=>by ring)
  have hL : M (fun T=>(L T)^2)≤k*v := by
    unfold M L
    simp_rw [uniform_face_present_sum_square]
    unfold M at hLv
    rw [uniform_face_moment_add,hLv,uniform_face_distinct_pair_moment q m S hm hS]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk.le hl.le) hPair)
  have hSq := uniform_face_moment_nonneg q S (fun T=>(z T-L T)^2) (fun _=>sq_nonneg _)
  have he (T : Finset V) : (z T-L T)^2=(z T)^2-2*(z T*L T)+(L T)^2 := by ring
  have hVar' := hVar
  have hCross' := hCross
  unfold M at hVar' hCross'
  simp only [he,uniform_face_moment_add,uniform_face_moment_sub,uniform_face_moment_smul,hVar',hCross'] at hSq
  have hSq' : 0≤uniformFaceVariance q S f-2*(k*v)+M (fun T=>(L T)^2) := hSq
  have hKv : k*v≤uniformFaceVariance q S f := by linarith only [hSq',hL]
  have hLow (x : UniformFaceSites q S) :
      uniformFaceVariance q (insert x.val S) f=
        uniformFaceMoment q (insert x.val S) (fun T=>(z T)^2)-(g x)^2 := by
    unfold uniformFaceVariance g z
    rw [(uniform_face_centered_moments q _ (hSpr x) f _).1,
      (uniform_face_centered_moments q _ (hSpr x) f _).2]
    ring
  have hTot : (∑ x,p x*uniformFaceVariance q (insert x.val S) f)=uniformFaceVariance q S f-v := by
    simp only [hLow,mul_sub,sum_sub_distrib,v]
    unfold p
    rw [uniform_face_moment_tower q m hr S (by omega) hS]
    exact congrArg (fun W=>W-v) hVar
  change (k-1)*uniformFaceVariance q S f≤k*_
  rw [hTot]
  nlinarith only [hKv]
end
end JSP960.CriticalQuery.Predictable

module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRestrictedAggregate
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedBudget
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedDuhamel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset NormedSpace JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_signed_second_candidate_residual {T : Type*} (A : Finset T)
    (v k x l r p : T→ℝ) (B D P L Q K C E : ℝ)
    (hD : 0≤D) (hB : 0≤B) (hP : 0≤P)
    (hv : ∀ t∈A,|v t-1|≤D ∧ |v t|≤B)
    (hk : ∀ t∈A,0≤k t) (hK : ∑ t∈A,k t≤K)
    (hxo : ∀ t∈A,|x t|≤P) (hxm : ∑ t∈A,|x t|≤Q)
    (hl : ∑ t∈A,|l t|≤L) (hr : ∑ t∈A,|r t|≤L)
    (hp : ∑ t∈A,|p t|≤C)
    (S : ℝ)
    (hMain : |(∑ t∈A,(2*k t*x t-(x t)^2))+4*S+4*S^2|≤E) :
    |(∑ t∈A,(v t*(2*k t*x t-(x t)^2-l t-r t-p t)+l t+r t))+4*S+4*S^2|≤
      E+D*(2*P*K+P*Q+2*L)+B*C := by
  let f := fun t=>2*k t*x t-(x t)^2
  let g := fun t=>(v t-1)*(f t-l t-r t)
  let j := fun t=>v t*p t
  have hf : ∑ t∈A,|f t|≤2*P*K+P*Q := by
    have hAbsK : ∑ t∈A,|k t|≤K :=
      (sum_congr rfl (fun t ht=>abs_of_nonneg (hk t ht))).trans_le hK
    have hGate := degree_gate_abs_mixed_product A x k P K hP hxo hAbsK
    have hSquare := degree_gate_abs_mixed_product A x x P Q hP hxo hxm
    have hg' : (∑ t∈A,|2*k t*x t|)≤2*P*K := by
      simp only [mul_assoc,abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
      rw [←mul_sum]
      have hh := mul_le_mul_of_nonneg_left hGate (show (0:ℝ)≤2 by norm_num)
      simpa only [abs_mul,mul_comm,mul_left_comm,mul_assoc] using hh
    have hX : (∑ t∈A,|(x t)^2|)≤P*Q := by simpa only [pow_two] using hSquare
    have H := sum_le_sum (fun t _ => abs_sub (2*k t*x t) ((x t)^2)) (s:=A)
    rw [sum_add_distrib] at H
    exact H.trans (add_le_add hg' hX)
  have hfR : ∑ t∈A,|f t-l t-r t|≤2*P*K+P*Q+2*L := by
    have h := sum_le_sum (s:=A) fun t _ => (abs_sub (f t-l t) (r t)).trans
      (add_le_add_right (abs_sub (f t) (l t)) _)
    simp only [sum_add_distrib] at h
    exact h.trans ((add_le_add (add_le_add hf hl) hr).trans_eq (by ring))
  have hg := degree_gate_abs_mixed_product A (fun t=>v t-1) (fun t=>f t-l t-r t)
    D _ hD (fun t ht=>(hv t ht).1) hfR
  have hj := degree_gate_abs_mixed_product A v p B C hB (fun t ht=>(hv t ht).2) hp
  have hE : (∑ t∈A,(v t*(2*k t*x t-(x t)^2-l t-r t-p t)+l t+r t))+4*S+4*S^2=
      ((∑ t∈A,f t)+4*S+4*S^2)+(∑ t∈A,g t)-(∑ t∈A,j t) := by
    rw [show (∑ t∈A,(v t*(2*k t*x t-(x t)^2-l t-r t-p t)+l t+r t))=
      ∑ t∈A,(f t+g t-j t) from Finset.sum_congr rfl (fun t _=>by dsimp [f,g,j]; ring)]
    rw [sum_sub_distrib,sum_add_distrib]
    ring
  rw [hE]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hMain
    ((abs_sum_le_sum_abs _ _).trans hg))) ((abs_sum_le_sum_abs _ _).trans hj))

theorem degree_gate_signed_second_parabolic_profile {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (A : V→L[ℝ] V) (w : V)
    (Z E : ℝ→V) (S P D ε : ℝ) (hS : 0≤S) (hP : 0≤P) (hD : 0≤D) (hε : 0≤ε)
    (hZA : ContinuousOn Z (Icc 0 S)) (hE : ContinuousOn E (Icc 0 S))
    (hZ0 : Z 0=0) (hAw : ‖A w-(2:ℝ) • w‖≤D)
    (hDE : ∀ s∈Ioo 0 S, HasDerivAt Z ((-A) (Z s)+(-4*s-4*s^2) • w+E s) s)
    (hOp : ∀ s∈Icc 0 S,‖exp ℝ ((-s) • A)‖≤P)
    (hNorm : ∀ s∈Icc 0 S,‖E s‖≤ε) :
    ‖Z S+(2*S^2) • w‖≤P*S*(ε+2*S^2*D) := by
  let e := A w-(2:ℝ) • w
  let U := fun s : ℝ=>-(2*s^2) • w
  let F := fun s : ℝ=>(-4*s-4*s^2) • w-(2*s^2) • e
  let H := fun s : ℝ=>E s+(2*s^2) • e
  have hU : Continuous U := by unfold U; fun_prop
  have hU₀ : Z 0=U 0 := by simp [hZ0,U]
  have Hc : Continuous (fun s : ℝ=>(2*s^2) • e) := by fun_prop
  have hH : ContinuousOn H (Icc 0 S) := hE.add Hc.continuousOn
  have hDF (s : ℝ) (hs : s∈Ioo 0 S) : HasDerivAt Z ((-A) (Z s)+F s+H s) s := by
    have h : (-A) (Z s)+F s+H s=(-A) (Z s)+(-4*s-4*s^2) • w+E s := by unfold F H; abel
    rw [h]
    exact hDE s hs
  have hDU (s : ℝ) (_ : s∈Ioo 0 S) : HasDerivAt U ((-A) (U s)+F s) s := by
    have h : (-A) (U s)+F s=(-4*s) • w := by
      simp only [U,F,e,ContinuousLinearMap.neg_apply,map_smul,map_neg,smul_sub,neg_smul,smul_smul,neg_neg]
      module
    rw [h]
    convert ((((hasDerivAt_id s).pow 2).const_mul (-2)).smul_const w) using 1
    · funext t; dsimp [U]; congr 1; ring
    · simp only [id_eq]; congr 1; ring
  have hBound (s : ℝ) (hs : s∈Icc 0 S) : ‖H s‖≤ε+2*S^2*D := by
    refine (norm_add_le _ _).trans (add_le_add (hNorm s hs) ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤2*s^2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 2) (by norm_num)) hAw (norm_nonneg _) (by positivity)
  have h := degree_gate_signed_duhamel_residual (-A) Z U F H S P (ε+2*S^2*D) hS hP (by positivity)
    hZA hU.continuousOn hH hU₀ hDF hDU (fun s hs=>by rw [smul_neg,←neg_smul]; exact hOp s hs) hBound
  simpa only [U,neg_smul,sub_neg_eq_add] using h

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

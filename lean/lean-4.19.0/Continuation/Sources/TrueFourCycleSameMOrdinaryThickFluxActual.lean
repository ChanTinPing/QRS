module

public import TrueFourCycleSameMOrdinaryThickFlux
@[expose] public section

/-! Source-only exact actual occupied flux specialization. The
codegree-centered matrix is supported on the true pre-state edge
roster. A missing edge never enters the Gram estimate. -/
namespace JSP960.TrueFourCycle
open Finset Real JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

theorem ordinary_thick_actual_occupied_flux (n : ℕ) (T : Finset Offer) (G : Graph)
    (_hn : 1≤n)
    (hLive : G.toFinset.Nonempty) (p P : ℝ) (hp : p∈Set.Ioc 0 (1:ℝ)) (hP : 1≤P) :
    let N := (n:ℝ)
    let d := N*p
    let h := N*p^2
    let k := √h
    let W : Fin n→Fin n→ℝ := prefixAdjacency G
    let B := signedCenter W p
    let Q := ((liveProposals T G).card:ℝ)
    1≤h → 1≤d → N*d*h/18≤Q →
    (∀ u,∑ v,W u v≤3*d) →
    (∀ u v,u≠v → |signedSquare B u v|≤P*k) →
    (∀ e∈G.toFinset,|((trackingWedges T G e).card:ℝ)-h|≤P*k) →
    |ordinaryThickFlux n T G p|/Q≤4096*P^3*d/√k := by
  intro N d h k W B Q hh hd hQ hRow hOff hC
  let E := ordinaryThickCodegreeCentered n T G
  let U := ordinaryThickOccupancy n G
  have hN : 0<N := by change (0:ℝ)<(n:ℝ); exact_mod_cast (show 0<n by omega)
  have hk : 1≤k := (Real.le_sqrt (by norm_num) (zero_le_one.trans hh)).mpr (by simpa only [one_pow] using hh)
  have hk2 : k^2=h := Real.sq_sqrt (zero_le_one.trans hh)
  have hd2 : d^2=N*k^2 := by rw [hk2]; unfold d h; ring
  have hK : 0≤P*k := mul_nonneg (zero_le_one.trans hP) (zero_le_one.trans hk)
  have hQ0 : 0<Q := (show 0<N*d*h/18 by positivity).trans_le hQ
  have hW (u v : Fin n) : W u v=0 ∨ W u v=1 := by unfold W prefixAdjacency; split <;> simp
  have hWS (u v : Fin n) : W u v=W v u := prefixAdjacency_symm G u v
  have hS (u v : Fin n) : B u v=B v u := by
    by_cases h : u=v
    · subst v
      rfl
    · simp only [B,signedCenter,ite_eq_right h,ite_eq_right (Ne.symm h),hWS u v]
  have hD (u : Fin n) : B u u=0 := by simp [B,W,signedCenter,prefixAdjacency]
  have hB (u v : Fin n) : |B u v|≤2 := by
    by_cases h : u=v
    · subst v
      simp [hD]
    · unfold B signedCenter
      rw [ite_eq_right h,sub_zero]
      rcases hW u v with hw|hw <;> rw [hw]
      · exact abs_le.mpr ⟨by linarith [hp.2],by linarith [hp.1]⟩
      · exact abs_le.mpr ⟨by linarith [hp.2],by linarith [hp.1]⟩
  have hB2 (u v : Fin n) : (B u v)^2≤W u v+p^2 := by
    by_cases h : u=v
    · subst v
      simp [hD,W,prefixAdjacency,sq_nonneg]
    · unfold B signedCenter
      rw [ite_eq_right h,sub_zero]
      rcases hW u v with hw|hw <;> rw [hw] <;> nlinarith only [hp.1]
  have hDrow (u : Fin n) : |signedSquare B u u|≤4*d := by
    have H : signedSquare B u u=∑ v,(B u v)^2 := by
      unfold signedSquare
      exact sum_congr rfl (fun v _=>by rw [hS v u,pow_two])
    rw [H,abs_of_nonneg (sum_nonneg (fun _ _=>sq_nonneg _))]
    have H' := sum_le_sum (fun v (_ : v∈(Finset.univ : Finset (Fin n)))=>hB2 u v)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at H'
    have hP2 : N*p^2≤d := by unfold d; nlinarith only [mul_nonneg hN.le (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2))]
    linarith only [H',hRow u,hP2]
  have hU (v : Fin n) : ((U v).card:ℝ)≤3*d := by
    have H : (∑ u,W v u)=(U v).card := by
      unfold W U ordinaryThickOccupancy prefixAdjacency
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [←H]
    exact hRow v
  have hCaps := ordinary_thick_occupied_kernel_caps B U (3*d) (P*k) (4*d)
    (by positivity) hK hU hDrow hOff
  have hGram (v u : Fin n) (_ : u∈U v) : (∑ j∈U v,|signedSquare B u j|)≤8*P*d*k :=
    (hCaps.1 v u).trans (by
      nlinarith only [hd,mul_nonneg (show 0≤d by positivity)
        (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hP hk))])
  have hF : (∑ v,∑ u,(signedSquare B u v)^2)≤32*P^2*N*d^2 := by
    refine hCaps.2.trans ?_
    simp only [Fintype.card_fin]
    change N*(4*d)^2+N^2*(P*k)^2≤32*P^2*N*d^2
    have H : N^2*(P*k)^2=P^2*N*d^2 := by rw [hd2]; ring
    rw [H]
    have hP2 : 1≤P^2 := one_le_pow₀ hP
    nlinarith only [mul_nonneg (sub_nonneg.mpr hP2) (show 0≤N*d^2 by positivity),
      mul_nonneg (sq_nonneg P) (show 0≤N*d^2 by positivity)]
  have hMean := ordinary_thick_mean_codegree_difference T G h (P*k) hLive hC
  have hPt (u v : Fin n) : |E u v|≤(2*P*k)*W u v := by
    by_cases hE : u≠v ∧ canonicalEdge u.val v.val∈G
    · have H := hC (canonicalEdge u.val v.val) (List.mem_toFinset.mpr hE.2)
      have hc :
          |((trackingWedges T G (canonicalEdge u.val v.val)).card:ℝ)-
            3*((liveProposals T G).card:ℝ)/(G.toFinset.card:ℝ)|≤2*P*k := by
        have hEq : ((trackingWedges T G (canonicalEdge u.val v.val)).card:ℝ)-
            3*((liveProposals T G).card:ℝ)/(G.toFinset.card:ℝ) =
            (((trackingWedges T G (canonicalEdge u.val v.val)).card:ℝ)-h)-
              (3*((liveProposals T G).card:ℝ)/(G.toFinset.card:ℝ)-h) := by ring
        rw [hEq]
        exact (abs_sub _ _).trans ((add_le_add H hMean).trans_eq (by ring))
      simpa only [E,ordinaryThickCodegreeCentered,W,prefixAdjacency,ite_eq_left hE,one_mul,mul_one] using hc
    · simp [E,ordinaryThickCodegreeCentered,W,prefixAdjacency,hE]
  have hSupp (v u : Fin n) (hu : u∉U v) : E u v=0 := by
    have hn' : ¬ (v≠u ∧ canonicalEdge v.val u.val∈G) :=
      fun h=>hu (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hz : W u v=0 := by rw [hWS u v]; simp [W,prefixAdjacency,hn']
    have H := hPt u v
    rw [hz,mul_zero] at H
    exact le_antisymm ((le_abs_self _).trans H) (by linarith only [neg_abs_le (E u v),H])
  have hSumW (v : Fin n) : (∑ u,W u v)≤3*d := by simpa only [←hWS v] using hRow v
  have hL : (∑ v,∑ u,|E u v|)≤6*P*N*d*k := by
    calc
      _ ≤ ∑ v,∑ u,(2*P*k)*W u v := sum_le_sum fun v _=>sum_le_sum fun u _=>hPt u v
      _ ≤ ∑ _v : Fin n,(2*P*k)*(3*d) := by
        apply sum_le_sum
        intro v _
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (hSumW v) (by positivity)
      _ = _ := by simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]; unfold N; ring
  have hM : (∑ v,∑ u,(E u v)^2)≤12*P^2*N*d*k^2 := by
    have hPt' (u v : Fin n) : (E u v)^2≤(2*P*k)^2*W u v := by
      rw [←sq_abs]
      have H := pow_le_pow_left₀ (abs_nonneg _) (hPt u v) 2
      rcases hW u v with hw|hw <;> simpa [hw] using H
    calc
      _ ≤ ∑ v,∑ u,(2*P*k)^2*W u v := sum_le_sum fun v _=>sum_le_sum fun u _=>hPt' u v
      _ ≤ ∑ _v : Fin n,(2*P*k)^2*(3*d) := by
        apply sum_le_sum
        intro v _
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (hSumW v) (sq_nonneg _)
      _ = _ := by simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]; unfold N; ring
  have HS := ordinary_thick_supported_tangent B E U hS hD hSupp
    (8*P*d*k) (4*d) 2 (32*P^2*N*d^2) (12*P^2*N*d*k^2) (6*P*N*d*k)
    (by positivity) (by positivity) (by norm_num) (by positivity) (by positivity)
    hGram hDrow hB hF hM hL
  have HB := ordinary_thick_occupied_defect_numbers N d k P Q hN hd hk hP (by rw [hk2]; exact hQ)
  rw [show (2:ℝ)^2=4 by norm_num] at HS
  unfold ordinaryThickFlux ordinaryThickDifferential
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left HS (by norm_num)) hQ0.le).trans HB

#print axioms ordinary_thick_actual_occupied_flux
end
end JSP960.TrueFourCycle

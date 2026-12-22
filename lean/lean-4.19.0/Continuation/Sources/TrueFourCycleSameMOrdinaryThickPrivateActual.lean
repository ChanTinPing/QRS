module

public import TrueFourCycleSameMOrdinaryThickPrivateCalibration
public import TrueFourCycleSameMOrdinaryThickGramRates
@[expose] public section

/-! Source-only private initializer comparison at the actual quarter
cut. The random raw centered adjacency score is kept as a separate
source, at the same nominal center and on the same prefix. -/
namespace JSP960.TrueFourCycle
open Finset Matrix Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators Topology Matrix
noncomputable section

def ordinaryThickRawScore (n i : ℕ) (G : Graph) : ℝ :=
  (ordinaryNominalCenter n/sharedBFLp n i)^4*signedC4 (ordinaryThickAdjacencyGram n i G)

theorem ordinary_signedC4_scale {V : Type*} [Fintype V] [DecidableEq V]
    (A : V→V→ℝ) (r : ℝ) :
    signedC4 (fun i j=>r*A i j)=r^4*signedC4 A := by
  have h (a b c d : V) : cycleWeight (fun i j=>r*A i j) a b c d=
      r^4*cycleWeight A a b c d := by unfold cycleWeight; ring
  change cycleFold (cycleWeight (fun i j=>r*A i j))/8=r^4*(cycleFold (cycleWeight A)/8)
  rw [show cycleWeight (fun i j=>r*A i j)=(fun a b c d=>r^4*cycleWeight A a b c d) from
    funext fun a=>funext fun b=>funext fun c=>funext fun d=>h a b c d,cycleFold_mul]
  ring

set_option maxHeartbeats 1500000 in
theorem ordinary_private_quarter_from_supported_gram (n r : ℕ) (hn : 12≤n) (a : ℝ)
    (G : Graph) (base : Offer) (P : ℝ) (hP : 1≤P) (hLog : 1≤Real.log (n:ℝ))
    (hGood : ordinaryThickGood n r a (actualCut (1/4:ℝ) n) G) :
    let i := actualCut (1/4:ℝ) n
    let p := sharedBFLp n i
    let h := sharedBFLD n i
    let d := (n:ℝ)*p
    let k := √h
    let R₀ := ordinaryNominalCenter n/p
    let W : Fin n→Fin n→ℝ := prefixAdjacency G
    let E (u v : Fin n) := nativePrefixGradientField n G base u v/R₀-W u v
    0<R₀ → R₀^4≤(h^2)⁻¹ →
    (∀ u v,|E u v|≤(P/k)*W u v) → P≤k →
    (∀ u,∑ v,W u v≤3*d) →
    (384*longInjectiveDelta n i*Real.log (n:ℝ)*h+2*p≤P*k) →
    ordinaryPrivateC4 n base (ordinaryNominalCenter n) G ≥
      ordinaryThickRawScore n i G-512*P^3*(n:ℝ)^(11/8:ℝ) := by
  intro i p h d k R₀ W E hR₀ hR₀4 hE hPk hRow hOff
  let N := (n:ℝ)
  let A : Matrix (Fin n) (Fin n) ℝ := ordinaryThickAdjacencyGram n i G
  let L : Matrix (Fin n) (Fin n) ℝ := E
  let U := ordinaryThickOccupancy n G
  let α := P/k
  have hN : 1≤N := by change (1:ℝ)≤(n:ℝ); exact_mod_cast (show 1≤n by omega)
  have hN0 : 0<N := zero_lt_one.trans_le hN
  have hIdx : i≤sharedBFLH n := ordinary_quarter_cut_le_shared n (by omega)
  have hp : 0<p := longInjective_density_pos hn hIdx
  have hp1 : p≤1 := longInjective_p_le_one (i:=i) hn
  have hh : 0<h := mul_pos hN0 (sq_pos_of_pos hp)
  have hk0 : 0<k := Real.sqrt_pos.mpr hh
  have hk2 : k^2=h := Real.sq_sqrt hh.le
  have hPCut : N^(-(1/4:ℝ))≤p := ordinary_quarter_density_floor hn
  have hkFloor : N^(1/4:ℝ)≤k := by
    refine (Real.le_sqrt (Real.rpow_nonneg hN0.le _) hh.le).mpr ?_
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hN0.le _) hPCut 2) hN0.le
    change _≤N*p^2
    refine le_trans ?_ H
    rw [←Real.rpow_mul_natCast hN0.le,←Real.rpow_mul_natCast hN0.le]
    conv_rhs => lhs; rw [←Real.rpow_one N]
    rw [←Real.rpow_add hN0]
    apply le_of_eq
    congr 1
    norm_num
  have hk : 1≤k := (Real.one_le_rpow hN (by norm_num)).trans hkFloor
  have hd2 : d^2=N*k^2 := by rw [hk2]; unfold d h sharedBFLD; ring
  have hd : 1≤d := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (by unfold d; positivity)
    rw [hd2]
    simpa only [one_pow] using one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hk)
  have hα : 0≤α := by unfold α; positivity
  have hα1 : α≤1 := (div_le_one₀ hk0).mpr hPk
  have hW (u v : Fin n) : W u v=0 ∨ W u v=1 := by unfold W prefixAdjacency; split <;> simp
  have hAD (u : Fin n) : A u u=0 := by simp [A,ordinaryThickAdjacencyGram,signedCenter,prefixAdjacency]
  have hLD (u : Fin n) : L u u=0 := by simp [L,E,nativePrefixGradientField,prefixAdjacency,W]
  have hAS : ∀ u v,A u v=A v u := by
    intro u v
    by_cases hu : u=v
    · subst v
      rfl
    · simp only [A,ordinaryThickAdjacencyGram,signedCenter,ite_eq_right hu,ite_eq_right (Ne.symm hu),prefixAdjacency_symm G u v]
  have hLS (u v : Fin n) : L u v=L v u := by
    simp only [L,E,W,ordinary_native_private_symm n base G u v,prefixAdjacency_symm G u v]
  have hOcc (v : Fin n) : (∑ u,W v u)=(U v).card := by
    unfold W U ordinaryThickOccupancy prefixAdjacency
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hU (v : Fin n) : ((U v).card:ℝ)≤3*d := by rw [←hOcc]; exact hRow v
  have hSupp (v u : Fin n) (hu : u∉U v) : L u v=0 := by
    have hZero : W v u=0 := by
      have hNeg : ¬ (v≠u ∧ canonicalEdge v.val u.val∈G) := fun hh=>hu (mem_filter.mpr ⟨mem_univ _,hh⟩)
      simp [W,prefixAdjacency,hNeg]
    have hAbs : |L v u|≤0 := by simpa only [hZero,mul_zero] using hE v u
    have h0 : L v u=0 := le_antisymm ((le_abs_self _).trans hAbs)
      (by linarith only [neg_abs_le (L v u),hAbs])
    exact (hLS u v).trans h0
  have hBefore (u v : Fin n) : (A u v)^2≤W u v+p^2 := by
    by_cases hu : u=v
    · subst v
      simp [hAD,W,prefixAdjacency,sq_nonneg]
    · change (signedCenter W p u v)^2≤_
      unfold signedCenter
      rw [ite_eq_right hu,sub_zero]
      rcases hW u v with hw|hw <;> rw [hw] <;> nlinarith only [hp.le]
  have hAfter (u v : Fin n) : ((A+L) u v)^2≤4*W u v+p^2 := by
    by_cases hu : u=v
    · subst v
      rw [Matrix.add_apply,hAD,hLD,add_zero]
      simp [W,prefixAdjacency,sq_nonneg]
    · have hBA : (A+L) u v=W u v+L u v-p := by
        rw [Matrix.add_apply]
        change signedCenter W p u v+L u v=W u v+L u v-p
        rw [signedCenter,ite_eq_right hu]
        ring
      rw [hBA]
      have hr := abs_le.mp (hE u v)
      change -(α*W u v)≤L u v ∧ L u v≤α*W u v at hr
      rcases hW u v with hw|hw
      · rw [hw,mul_zero] at hr
        rw [hw,show L u v=0 by linarith only [hr.1,hr.2]]
        ring_nf
        exact le_rfl
      · rw [hw,mul_one] at hr
        rw [hw]
        have hLo : 0≤1+L u v := by linarith only [hr.1,hα1]
        have hHi : 1+L u v≤2 := by linarith only [hr.2,hα1]
        nlinarith only [mul_nonneg hLo hp.le,pow_le_pow_left₀ hLo hHi 2]
  have sumW (v : Fin n) : (∑ u,W u v)≤3*d := by
    simpa only [W,prefixAdjacency_symm G v] using hRow v
  have hD (v : Fin n) : |signedSquare A v v|≤4*d := by
    have H : signedSquare A v v=∑ u,(A v u)^2 := by
      unfold signedSquare
      exact sum_congr rfl (fun u _=>by rw [hAS u v,pow_two])
    rw [H,abs_of_nonneg (sum_nonneg (fun _ _=>sq_nonneg _))]
    have H' := sum_le_sum (fun u (_ : u∈(Finset.univ : Finset (Fin n)))=>hBefore v u)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at H'
    have hP2 : (n:ℝ)*p^2≤d := by
      unfold d
      nlinarith only [mul_nonneg hN0.le (mul_nonneg hp.le (sub_nonneg.mpr hp1))]
    linarith only [H',hRow v,hP2]
  have hSq (u v : Fin n) (hu : u≠v) : |signedSquare A u v|≤P*k :=
    (ordinary_thick_host_centered_square hn G hGood hLog u v hu).trans hOff
  have hKd := ordinary_thick_occupied_kernel_caps A U (3*d) (P*k) (4*d)
    (by positivity) (by positivity) hU hD hSq
  have hRcap (v u : Fin n) (_ : u∈U v) : (∑ w∈U v,|signedSquare A u w|)≤8*P*d*k :=
    (hKd.1 v u).trans (by
      have h := mul_nonneg (show 0≤d by positivity)
        (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hP hk))
      nlinarith only [hd,h])
  have hF : (∑ v,∑ u,(signedSquare A u v)^2)≤32*P^2*N*d^2 := by
    refine hKd.2.trans ?_
    simp only [Fintype.card_fin]
    change N*(4*d)^2+N^2*(P*k)^2≤32*P^2*N*d^2
    have H : N^2*(P*k)^2=P^2*N*d^2 := by rw [hd2]; ring
    rw [H]
    have hP2 : 1≤P^2 := one_le_pow₀ hP
    nlinarith only [mul_nonneg (sub_nonneg.mpr hP2) (show 0≤N*d^2 by positivity),
      mul_nonneg (sq_nonneg P) (show 0≤N*d^2 by positivity)]
  have hAbsSum : (∑ v,∑ u,|L u v|)≤3*P*N*d/k := by
    calc
      _ ≤ ∑ v,∑ u,α*W u v := sum_le_sum (fun v _=>sum_le_sum (fun u _=>hE u v))
      _ ≤ ∑ _v : Fin n,α*(3*d) := by
        refine sum_le_sum fun v _=>?_
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (sumW v) hα
      _ = _ := by simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]; unfold α N; ring
  have hSqSum : (∑ v,∑ u,(L u v)^2)≤3*P^2*N*d/k^2 := by
    have hPt (u v : Fin n) : (L u v)^2≤α^2*W u v := by
      rw [←sq_abs]
      have H := pow_le_pow_left₀ (abs_nonneg _) (hE u v) 2
      rcases hW u v with hw|hw <;> simpa [hw,L,α] using H
    calc
      _ ≤ ∑ v,∑ u,α^2*W u v := sum_le_sum (fun v _=>sum_le_sum (fun u _=>hPt u v))
      _ ≤ ∑ _v : Fin n,α^2*(3*d) := by
        refine sum_le_sum fun v _=>?_
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (sumW v) (sq_nonneg α)
      _ = _ := by simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]; unfold α N; ring
  have hSizeA (u v : Fin n) : |A u v|≤2 := by
    by_cases hu : u=v
    · subst v
      simp [hAD]
    · change |signedCenter W p u v|≤2
      simp only [signedCenter,ite_eq_right hu,sub_zero]
      rcases hW u v with hw|hw <;> rw [hw] <;> exact abs_le.mpr ⟨by linarith [hp1,hp.le],by linarith [hp1,hp.le]⟩
  have hRowSq (A' : Matrix (Fin n) (Fin n) ℝ) (f : ℝ) (hf : f∈Set.Icc 0 4)
      (hA' : ∀ u v,(A' u v)^2≤f*W u v+p^2) (u : Fin n) :
      effectiveProxyRowSquare (A' u)≤16*d := by
    have H := sum_le_sum (fun v (_ : v∈(Finset.univ : Finset (Fin n)))=>hA' u v)
    unfold effectiveProxyRowSquare
    simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at H
    have hP2 : (n:ℝ)*p^2≤d := by
      unfold d
      nlinarith only [mul_nonneg hN0.le (mul_nonneg hp.le (sub_nonneg.mpr hp1))]
    nlinarith only [H,hd,hP2,mul_le_mul_of_nonneg_left (hRow u) hf.1,
      mul_le_mul_of_nonneg_right hf.2 (show 0≤3*d by positivity)]
  have lower := ordinary_thick_weighted_lower_from_gram A L U hAS hLS hAD hLD hSupp
    (8*P*d*k) (4*d) 2 (32*P^2*N*d^2) (3*P^2*N*d/k^2) (3*P*N*d/k) (16*d)
    (by positivity) (by positivity) (by norm_num) (by positivity) (by positivity) (by positivity)
    hRcap hD hSizeA hF hSqSum hAbsSum
    (hRowSq A 1 (by norm_num) (by simpa only [one_mul] using hBefore))
    (hRowSq (A+L) 4 (by norm_num) hAfter)
  have hR4 : R₀^4≤(k^4)⁻¹ := by
    rw [show k^4=(k^2)^2 by ring,hk2]
    exact hR₀4
  have price := ordinary_thick_private_rates N d k P R₀ hN hd hk hP hd2 hR4 hkFloor
  dsimp only at price
  have hCenter : signedCenter (nativePrefixGradientField n G base) (ordinaryNominalCenter n) =
      fun u v=>R₀*(A+L) u v := by
    funext u v
    by_cases hu : u=v
    · subst v
      simp [signedCenter,nativePrefixGradientField,hAD,hLD,Matrix.add_apply]
    · change signedCenter (nativePrefixGradientField n G base) (ordinaryNominalCenter n) u v =
        R₀*(signedCenter W p u v+E u v)
      simp only [signedCenter,ite_eq_right hu,sub_zero,E,W]
      have H : R₀*p=ordinaryNominalCenter n := by unfold R₀; exact div_mul_cancel₀ _ hp.ne'
      rw [show R₀*(prefixAdjacency G u v-p+
          (nativePrefixGradientField n G base u v/R₀-prefixAdjacency G u v)) =
          nativePrefixGradientField n G base u v-R₀*p by field_simp [hR₀.ne']; ring,H]
  unfold ordinaryPrivateC4 ordinaryThickRawScore
  have hScale := (congrArg (fun X : Fin n→Fin n→ℝ => signedC4 X) hCenter).trans
    (ordinary_signedC4_scale (A+L) R₀)
  rw [hScale]
  have H := mul_le_mul_of_nonneg_left lower (pow_nonneg hR₀.le 4)
  nlinarith only [H,price]

#print axioms ordinary_private_quarter_from_supported_gram
end
end JSP960.TrueFourCycle

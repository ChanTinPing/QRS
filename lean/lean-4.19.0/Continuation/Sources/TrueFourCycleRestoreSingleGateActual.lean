module

public import TrueFourCycleRestoreSingleGateFold
public import TrueFourCycleRestoreActualPassiveGram
public import TrueFourCycleRestoreRankRemainderEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Filter JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators Classical Topology
noncomputable section

def restoreSingleGateActualAxis (n : ℕ) (G : Graph) (a b c d : Fin n) : ℝ :=
  let Q := benchmark (lowerCommonD n) 1
  let b₀ := nativePrefixMeanDensity n G
  let A := prefixAdjacency G
  let B := fun x y=>Q*signedCenter A (b₀/Q) x y
  restoreSingleAxis A B (restoreHomogeneousSingleGate (lowerCommonD n) b₀) a b c d

set_option maxHeartbeats 900000 in
/-- Deterministic signed single-gate aggregate on the same tracked
    physical prefix and forecast. No conditioned surrogate graph or
    termwise centering error appears inside the signed fold. -/
theorem restore_actual_single_gate_axis_bound (n : ℕ) (hn : 12≤n) (G : Graph)
    (hStrip : sharedBFLBeforeStrips n canonicalBFLM canonicalBFLGamma (lowerCommonSteps n) G)
    (hDegree : ¬sharedBFLDegreeBad n canonicalBFLError
      ⟨G,lowerCommonSteps n,fun _=>0,fun _=>0⟩)
    (r : ℝ) (hr : r∈Icc (0:ℝ) 1)
    (hForecast : |nativePrefixMeanDensity n G-restoreNominalCenter n|≤r*restoreNominalCenter n)
    (hD : 1≤lowerCommonD n) (hp : t4CutP n≤1/2)
    (he : restorePassiveStripeRadius n∈Icc (0:ℝ) 1)
    (hd : 2*r+(2*lowerCommonD n)⁻¹≤1) :
    |cycleFold (restoreSingleGateActualAxis n G)|≤
      40*(n:ℝ)^(3/2:ℝ)*
        (3*restorePassiveStripeRadius n+7*(2*r+(2*lowerCommonD n)⁻¹)
          +5/(lowerCommonD n)) := by
  let N := (n:ℝ)
  let D := lowerCommonD n
  let p := t4CutP n
  let Q := benchmark D 1
  let b := nativePrefixMeanDensity n G
  let A : Fin n→Fin n→ℝ := prefixAdjacency G
  let X : Fin n→Fin n→ℝ := fun i j=>Q*signedCenter A (b/Q) i j
  let ε := restorePassiveStripeRadius n
  let δ := 2*r+(2*D)⁻¹
  let C := restoreHomogeneousSingleGate D b
  have hn0 : 0<N := by unfold N; exact_mod_cast (show 0<n by omega)
  have hD0 : 0<D := by change 1≤D at hD; linarith
  have hp0 : 0<p := (restore_cut_fraction_bounds n hn).2.1
  have hDbase : D=N*p^2 := rfl
  have hQ : 0<Q := benchmark_pos hD0.le (by norm_num : (0:ℝ)≤1)
  have hδ : δ∈Icc (0:ℝ) 1 := by
    refine ⟨?_,hd⟩
    unfold δ
    exact add_nonneg (mul_nonneg (by norm_num) hr.1)
      (inv_nonneg.mpr (by positivity))
  obtain ⟨hf0,hf⟩ := restore_forecast_relative_to_cut n hn b r hr.1 hr.2 hD hForecast
  change 0≤b/Q at hf0
  change |b/Q-p|≤δ*p at hf
  change p≤1/2 at hp
  have hRatio : b/Q≤1 := by
    have hF := (le_abs_self (b/Q-p)).trans hf
    have hP : δ*p≤p := by simpa using mul_le_mul_of_nonneg_right hδ.2 hp0.le
    linarith only [hF.trans hP,hp]
  have hb0 : 0≤b := by
    have h := mul_nonneg hf0 hQ.le
    rwa [div_mul_cancel₀ b hQ.ne'] at h
  have hbQ : b≤Q := by simpa using (div_le_iff₀ hQ).mp hRatio
  have hA (u v : Fin n) : 0≤A u v := by unfold A prefixAdjacency; split <;> norm_num
  have hA₀ (u : Fin n) : A u u=0 := by simp [A,prefixAdjacency]
  have hA₁ (u v : Fin n) : |A u v|≤1 := by unfold A prefixAdjacency; split <;> norm_num
  have hX₀ (u : Fin n) : X u u=0 := by simp [X,signedCenter,hA₀]
  have hXB (u v : Fin n) : |X u v|≤Q := by
    unfold X
    rw [abs_mul,abs_of_pos hQ]
    refine (mul_le_mul_of_nonneg_left ?_ hQ.le).trans_eq (mul_one _)
    unfold signedCenter
    by_cases huv : u=v
    · rw [ite_eq_left huv,sub_self,sub_zero]
      exact hA₁ u v
    · rw [ite_eq_right huv,sub_zero]
      have hAu := (le_abs_self (A u v)).trans (hA₁ u v)
      exact abs_le.mpr ⟨by linarith only [hA u v,hRatio],by linarith only [hAu,hf0]⟩
  have hPair (u v w : Fin n) : |X u v*X v w|≤Q^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (hXB u v) (hXB v w) (abs_nonneg _) hQ.le
  have hCount : 2≤Fintype.card (Fin n) := by simp; omega
  have hGram (u v : Fin n) (hne : u≠v) :
      |signedSquare X u v|≤Q^2*((3*ε+7*δ)*D+(2+2*δ)*p) := by
    obtain ⟨hSq,hL,hR⟩ := restore_actual_passive_row_stripes n hn G hStrip hDegree u v hne
    simpa only [Fintype.card_fin,mul_assoc,←hDbase,N] using
      restore_single_gate_passive_gram A p (b/Q) Q ε δ hne hCount hp0.le hf0 hQ.le he hδ hf hA (hA₁ u v)
        (by simpa [A,p,ε] using hSq) (by simpa [A,p,ε] using hL) (by simpa [A,p,ε] using hR)
  have hCode (u v : Fin n) (hne : u≠v) : signedSquare A u v≤2*D := by
    have h := (restore_actual_passive_row_stripes n hn G hStrip hDegree u v hne).1
    change |signedSquare A u v-N*p^2|≤ε*N*p^2 at h
    rw [mul_assoc ε N,←hDbase] at h
    linarith only [(abs_le.mp h).2,mul_le_mul_of_nonneg_right he.2 hD0.le]
  have hRow (u : Fin n) : (∑ v,A u v)≤2*N*p := by
    let z : Fin n := ⟨0,by omega⟩
    let o : Fin n := ⟨1,by omega⟩
    have hzo : z≠o := fun h=>Nat.zero_ne_one (congrArg Fin.val h)
    obtain ⟨v,hv⟩ : ∃ v : Fin n,u≠v := by
      by_cases hu : u=z
      · exact ⟨o,hu ▸ hzo⟩
      · exact ⟨z,hu⟩
    have h := (restore_actual_passive_row_stripes n hn G hStrip hDegree u v hv).2.1
    change |(∑ v,A u v)-(N-1)*p|≤ε*N*p at h
    linarith only [(abs_le.mp h).2,mul_le_mul_of_nonneg_right he.2 hn0.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he.2 hn0.le) hp0.le,hp0.le]
  have hTri := restore_ordered_triangle_row_bound A (2*D) (2*N*p) hA hA₀ hCode hRow (by positivity)
  have hQscale : Q^2*D≤1 := by
    have hq2 : Q^2=(1+2*D)⁻¹ := by
      unfold Q benchmark
      rw [mul_one,inv_pow,Real.sq_sqrt (by positivity)]
    rw [hq2,inv_mul_eq_div]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hSmall : Q^2*((3*ε+7*δ)*D+(2+2*δ)*p)+Q^2 ≤ 3*ε+7*δ+5/D := by
    have hC0 : 0≤3*ε+7*δ := add_nonneg
      (mul_nonneg (by norm_num) he.1) (mul_nonneg (by norm_num) hδ.1)
    have hP : (2+2*δ)*p≤4 := by
      have hB : 2+2*δ≤4 := by linarith only [hδ.2]
      have hp1 : p≤1 := hp.trans (by norm_num)
      exact (mul_le_mul hB hp1 hp0.le (by norm_num)).trans_eq (mul_one _)
    have hD' : Q^2≤1/D := (le_div_iff₀ hD0).mpr hQscale
    calc
      _ = (3*ε+7*δ)*(Q^2*D)+Q^2*((2+2*δ)*p+1) := by ring
      _ ≤ (3*ε+7*δ)*1+(1/D)*5 := add_le_add (mul_le_mul_of_nonneg_left hQscale hC0)
        (mul_le_mul hD' (by linarith only [hP])
          (by have := hδ.1; positivity) (by positivity))
      _ = _ := by ring
  have hc := restore_single_gate_scalar_bound D b hD0 hb0 (hbQ.trans (by linarith))
  have hCtri : |C| *(∑ a,∑ b,∑ c,restoreTWeight A a b c)≤40*N^(3/2:ℝ) := by
    have hTri0 : 0≤∑ a,∑ b,∑ c,restoreTWeight A a b c :=
      sum_nonneg fun a _=>sum_nonneg fun b _=>sum_nonneg fun c _=>
        mul_nonneg (mul_nonneg (hA a b) (hA b c)) (hA a c)
    have hTle : (∑ a,∑ b,∑ c,restoreTWeight A a b c)≤4*N^2*p*D := by
      rw [Fintype.card_fin] at hTri
      exact hTri.trans_eq (by change N*(2*D)*(2*N*p)=_; ring)
    have hRad : (2*D)^(-1/2:ℝ)≤(Real.sqrt D)⁻¹ := by
      rw [show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg (by positivity),←Real.sqrt_eq_rpow]
      exact inv_anti₀ (Real.sqrt_pos.mpr hD0)
        (Real.sqrt_le_sqrt (show D≤2*D by linarith only [hD0]))
    have hDroot : Real.sqrt D=Real.sqrt N*p := by
      rw [hDbase,Real.sqrt_mul hn0.le,Real.sqrt_sq_eq_abs,abs_of_pos hp0]
    calc
      _ ≤ (10*Q^2*(Real.sqrt D)⁻¹)*(4*N^2*p*D) :=
        mul_le_mul (hc.trans (mul_le_mul_of_nonneg_left hRad (by positivity))) hTle hTri0 (by positivity)
      _ = 40*(Q^2*D)*(N^2*p*(Real.sqrt D)⁻¹) := by ring
      _ ≤ 40*1*(N^2*p*(Real.sqrt D)⁻¹) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQscale (by norm_num))
          (by positivity)
      _ = _ := by
        rw [hDroot,Real.sqrt_eq_rpow]
        have hnz := (Real.rpow_pos_of_pos hn0 (1/2:ℝ)).ne'
        field_simp [hp0.ne',hnz]
        have hPow : N^(3/2:ℝ)*N^(1/2:ℝ)=N^2 := by
          rw [←Real.rpow_add hn0, ←Real.rpow_natCast N 2]
          norm_num
        rw [←hPow]
        ring
  change |cycleFold (restoreSingleAxis A X C)|≤_
  refine (restore_single_axis_gram_bound A X C _ _ hA hA₀ hX₀ hGram hPair).trans ?_
  rw [mul_right_comm]
  refine mul_le_mul hCtri hSmall ?_ (by positivity)
  have hε0 := he.1
  have hδ0 := hδ.1
  positivity

end
end JSP960.TrueFourCycle

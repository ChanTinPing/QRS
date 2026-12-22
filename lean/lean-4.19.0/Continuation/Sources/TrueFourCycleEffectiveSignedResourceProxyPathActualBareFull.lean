module

public import TrueFourCycleEffectiveSignedResourceProxyPathStaticFullBill
public import TrueFourCycleEffectiveSignedResourceProxyPathBareLinkFromField
public import TrueFourCycleEffectiveRelativeCoreBanGrowth
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset MeasureTheory Matrix
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 9000000 in
/-- The same actual bare field pays the full occupied positive
replacement roster after one flat block. This is the D-scale bill
before multiplying by a core-ban relative error. -/
theorem effective_proxy_actual_bare_full_bound
    {a c : ℝ} (ha : 0<a) (hc : 0≤c) :
    ∀ᶠ N : ℕ in atTop,∀ (g : Graph) (all : Finset Offer)
      (T : Type) [DecidableEq T] (Γ : Catalog (E:=CutEdge g) (T:=T))
      (K : C(ClockWindow,(CutEdge g×T)→ℝ)) (J s : ℕ),
      let D := lowerCommonD N
      0<D → NativeTerminalEndpoint N a all g →
      EffectiveProxyPrivateData Γ (extendMap K) D →
      EffectiveProxyPhysicalOperatorPackage g D N J s (effectiveProxyPrivateClampedRatio Γ K D) →
      ∀ u : GraphVertex g,∀ L : ℕ,s≤L →
      (L:ℝ)+1≤c*(1+Real.log (N:ℝ))^2 →
      let A := effectivePhysicalLink g u D
      let I := effectivePhysicalSpoke g u
      (∑ x : I,∑ y : Fin L→I,
        (D*A ((Fin.cons (α:=fun _ : Fin (L+1)=>I) x y) (Fin.last L)) x)*effectiveProxyStaticWordWeight A x y) ≤
        4*D*(1+(s:ℝ)*10^s) := by
  have hLog : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hFeat := effective_core_polylog_ban_admitted (v:=a/2) (c:=c) (by positivity) hc
  have hRpow := (((tendsto_rpow_neg_atTop (show 0<a/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))).eventually_le_const hLog
  filter_upwards [hFeat,hRpow,eventually_ge_atTop (1:ℕ)] with N hFeat hRpow hN
  intro g all T hT Γ K J s D hD hg hp hOp u L hLength hLimit A I
  let := effective_physical_spoke_nonempty g u
  let δ := (N:ℝ)^(-a)
  let p := 1+δ
  let C := 1+(s:ℝ)*10^s
  let nV := (Fintype.card I:ℝ)
  let d := C*nV⁻¹
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hδ : 0≤δ := by unfold δ;positivity
  have hp' : 1≤p := by unfold p;linarith
  have hnV : 0<nV := by unfold nV;exact_mod_cast Fintype.card_pos
  have hd : 0≤d := by unfold d C;positivity
  have hL : (L:ℝ)+1≤(N:ℝ)^(a/2) := hLimit.trans hFeat
  have hs : ((L+1:ℕ):ℝ)*δ≤Real.log 2 := by
    rw [Nat.cast_add,Nat.cast_one]
    refine (mul_le_mul_of_nonneg_right hL hδ).trans ?_
    unfold δ
    rw [←Real.rpow_add hN0,show a/2 + -a=-(a/2) by ring]
    exact hRpow
  have hpL : p^(L+1)≤2 := by
    calc
      _ ≤ (Real.exp δ)^(L+1) := pow_le_pow_left₀ (by linarith)
        (by unfold p; simpa only [add_comm] using Real.add_one_le_exp δ) _
      _ = Real.exp (((L+1:ℕ):ℝ)*δ) := by rw [Real.exp_natCast_mul]
      _ ≤ _ := by rw [←Real.exp_log (by norm_num : 0<(2:ℝ))];exact Real.exp_le_exp.mpr hs
  have hA (i j : I) : 0≤A i j := by unfold A effectivePhysicalLink;split <;> positivity
  have hFlat : ∀ i j : I,|(A^s) i j|≤d :=
    effective_proxy_bare_link_flat_of_field Γ K hD hp hOp u
  obtain ⟨hRow,hCol⟩:=effective_proxy_bare_native_row_near_unit hg hD u
  let M : Matrix I I ℝ := fun x z=>D*A z x
  have hM (x z : I) : 0≤M x z := mul_nonneg hD.le (hA z x)
  have hMass : (∑ x,∑ z,M x z)≤nV*(D*p) := by
    have hM' (x : I) : (∑ z,M x z) ≤ D*p := by
      unfold M
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ hD.le
      exact (sum_le_sum fun i _=>le_abs_self (A i x)).trans (hCol x)
    exact (sum_le_sum fun x _=>hM' x).trans_eq (by simp [nV])
  have hp2 : p≤2 := by
    have H := hpL
    have h := pow_le_pow_right₀ hp' (show 1≤L+1 by omega)
    simpa only [pow_one] using h.trans H
  have hpow : p^(L-s)≤2 := (pow_le_pow_right₀ hp' (by omega)).trans hpL
  have H := effective_proxy_static_full_word_bill A M s L hLength (by linarith) hd hM hCol hFlat
  refine H.trans ?_
  calc
    _ ≤ (nV*(D*p))*(d*2) :=
      mul_le_mul hMass (mul_le_mul_of_nonneg_left hpow hd) (by positivity) (by positivity)
    _ = (2*D*C)*p := by
      unfold d
      field_simp [hnV.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_left hp2 (by unfold C;positivity)).trans_eq (by ring)

#print axioms effective_proxy_actual_bare_full_bound
end
end JSP960.TrueFourCycle

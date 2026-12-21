module

public import CriticalQueryActualLateNativeMarkerRates
@[expose] public section

/-! Actual exact-endpoint marker bill in a single algebraic scale.
The unresolved sharp degree input appears only as total population
energy; all other terms use codegree/degree/row bounds already
certified on one actual terminal event. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
set_option linter.unnecessarySeqFocus false
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeMarkerDepthConstant (s : ℕ) : ℝ :=
  ((2:ℝ)^s*4)^(6*(s+1))*4^(6*(s+1))

def nativeMarkerScaleTerms (B C E : ℝ) (s depth radius : ℕ) : Fin 14→ℝ :=
  ![1,C,(s:ℝ)+1,2,2*C*B,2*nativeMarkerDepthConstant s*B,4*B,4*B^2,B+1,
    oneOrdinalScoreFactor s*E,
    16*B*(B+1)*((2*s+1:ℕ):ℝ)+27+24*E+4*E^2,8*B+2,C*(C+2)^radius,C*(C+2)^depth]

def nativeMarkerScale (B C E : ℝ) (s depth radius : ℕ) : ℝ :=
  ∑ j,nativeMarkerScaleTerms B C E s depth radius j

theorem native_marker_scale_covers (B C E : ℝ) (s depth radius : ℕ)
    (hB : 0≤B) (hC : 0≤C) (hE : 0≤E) (i : Fin 14) :
    nativeMarkerScaleTerms B C E s depth radius i≤nativeMarkerScale B C E s depth radius := by
  unfold nativeMarkerScale
  have h (j : Fin 14) : 0≤nativeMarkerScaleTerms B C E s depth radius j := by
    fin_cases j
    · change (0:ℝ)≤1; norm_num
    · exact hC
    · change 0≤(s:ℝ)+1; positivity
    · change (0:ℝ)≤2; norm_num
    · change 0≤2*C*B; positivity
    · change 0≤2*nativeMarkerDepthConstant s*B; unfold nativeMarkerDepthConstant; positivity
    · change 0≤4*B; positivity
    · change 0≤4*B^2; positivity
    · change 0≤B+1; positivity
    · change 0≤oneOrdinalScoreFactor s*E; unfold oneOrdinalScoreFactor; positivity
    · change 0≤16*B*(B+1)*((2*s+1:ℕ):ℝ)+27+24*E+4*E^2; positivity
    · change 0≤8*B+2; positivity
    · change 0≤C*(C+2)^radius; positivity
    · change 0≤C*(C+2)^depth; positivity
  exact single_le_sum (fun j _=>h j) (mem_univ i)

set_option maxHeartbeats 1800000 in
theorem native_exact_marker_budget_from_population_energy [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (R E ε : ℝ) (K U J s depth radius : ℕ)
    (hR : 2≤R) (hE : 1≤E) (hε0 : 0≤ε) (hε : ε≤1/√R)
    (hN : (Fintype.card V:ℝ)=R^2)
    (hDL : R/2≤FixedRawHostWindow.mean G) (hDU : FixedRawHostWindow.mean G≤R)
    (hΔ : (Wh.Δ:ℝ)≤2*R) (hK : Wh.K=K)
    (hEnergy : (euclid (fun x=>degreeReal G x-FixedRawHostWindow.mean G))^2≤E^2*R^3) :
    let D := FixedRawHostWindow.mean G
    let q := D/((Fintype.card V:ℝ)-1)
    let β := ((Wh.cap*U:ℕ):ℝ)*Wh.B/D
    let H := nativeMarkerScale Wh.B Wh.cap E s depth radius
    canonicalFullMarkerBudget G Wh K U J s depth radius q ε β≤
      lateSurplusMacroBudget R K U J (100*H^4) := by
  dsimp only
  let D := FixedRawHostWindow.mean G
  let N := (Fintype.card V:ℝ)
  let q := D/(N-1)
  let B : ℝ := Wh.B
  let C : ℝ := Wh.cap
  let β := ((Wh.cap*U:ℕ):ℝ)*Wh.B/D
  let H := nativeMarkerScale B C E s depth radius
  have hR0 : 0<R := by linarith
  have hR1 : 1≤R := by linarith
  have hD : 0<D := Wh.mean_pos
  have hN0 : 0<N := by change (0:ℝ)<(Fintype.card V:ℝ); exact_mod_cast (show 0<Fintype.card V from Fintype.card_pos)
  have hND : 0<N-1 := by change N=R^2 at hN; rw [hN]; nlinarith only [hR,sq_nonneg (R-2)]
  have hNhalf : N/2≤N-1 := by change N=R^2 at hN; rw [hN]; nlinarith only [hR,sq_nonneg (R-2)]
  have hE0 : 0≤E := by linarith
  have hB0 : 0≤B := Nat.cast_nonneg _
  have hC0 : 0≤C := Nat.cast_nonneg _
  have hBound (i : Fin 14) := native_marker_scale_covers B C E s depth radius hB0 hC0 hE0 i
  have hh0 : 1≤H := hBound 0
  have hh1 : C≤H := hBound 1
  have hh2 : ((s:ℝ)+1)≤H := hBound 2
  have hh3 : 2≤H := hBound 3
  have hh4 : 2*C*B≤H := hBound 4
  have hh5 : 2*nativeMarkerDepthConstant s*B≤H := hBound 5
  have hh6 : 4*B≤H := hBound 6
  have hh7 : 4*B^2≤H := hBound 7
  have hh8 : B+1≤H := hBound 8
  have hh9 : oneOrdinalScoreFactor s*E≤H := hBound 9
  have hh10 : 16*B*(B+1)*((2*s+1:ℕ):ℝ)+27+24*E+4*E^2≤H := hBound 10
  have hh11 : 8*B+2≤H := hBound 11
  have hh12 : C*(C+2)^radius≤H := hBound 12
  have hh13 : C*(C+2)^depth≤H := hBound 13
  have hDsq : R^2/4≤D^2 := by
    have he := (sq_le_sq₀ (show (0:ℝ)≤R/2 by positivity) hD.le).mpr hDL
    linarith only [he]
  have hq : q≤2/R := by
    have h := div_le_div_of_nonneg_left hD.le (show 0<N/2 by positivity) hNhalf
    have hh := div_le_div_of_nonneg_right hDU (show 0≤N/2 by positivity)
    exact h.trans (hh.trans_eq (by change N=R^2 at hN; rw [hN]; field_simp [hR0.ne']; ring))
  have hV : terminalRelativeDegreeVariance G≤(2*E)^2/R := by
    rw [literal_host_relative_variance_eq_energy G hD]
    change (euclid (fun x=>degreeReal G x-D))^2/(N*D^2)≤_
    have h := div_le_div_of_nonneg_right hEnergy (show 0≤N*D^2 by positivity)
    have h' := div_le_div_of_nonneg_left (show 0≤E^2*R^3 by positivity)
      (show 0<N*(R^2/4) by positivity) (mul_le_mul_of_nonneg_left hDsq hN0.le)
    apply h.trans (h'.trans_eq ?_)
    change N=R^2 at hN
    rw [hN]
    field_simp [hR0.ne']
    ring
  have hRbill := literal_mark_rate_bill_native_scale G Wh R (2*E) ε (2*s+1) hR (by linarith)
    hε0 hε hN hDL hDU hV
  apply exact_marker_budget_scaled_upper G Wh K U J s depth radius q ε β R H hR1 hh0
    (div_nonneg hD.le hND.le) hε0 (by dsimp [β]; positivity)
  · exact hh1
  · push_cast; exact hh2
  · exact hq.trans (div_le_div_of_nonneg_right hh3 hR0.le)
  · have h := div_le_div_of_nonneg_left (show (0:ℝ)≤C*(U:ℝ)*B by positivity) (half_pos hR0) hDL
    have h' := mul_le_mul_of_nonneg_right hh4 (Nat.cast_nonneg (α:=ℝ) U)
    have hh : β≤(2*C*B)*(U:ℝ)/R := by
      unfold β
      push_cast
      convert h using 1 <;> field_simp [hR0.ne'] <;> ring
    exact hh.trans (div_le_div_of_nonneg_right h' hR0.le)
  · have hh : frozenLiteralTripleBudget G Wh s≤2*nativeMarkerDepthConstant s*B/R := by
      have h := mul_le_mul_of_nonneg_right hΔ hB0
      have h' : 0≤nativeMarkerDepthConstant s/N := by unfold nativeMarkerDepthConstant; positivity
      have hh := mul_le_mul_of_nonneg_left h h'
      calc
        frozenLiteralTripleBudget G Wh s=(nativeMarkerDepthConstant s/N)*((Wh.Δ:ℝ)*B) := by
          unfold frozenLiteralTripleBudget nativeMarkerDepthConstant N B
          ring
        _≤_ := hh
        _=_ := by change N=R^2 at hN; rw [hN]; field_simp [hR0.ne']; ring
    exact hh.trans (div_le_div_of_nonneg_right hh5 hR0.le)
  · have hh := div_le_div_of_nonneg_left (show (0:ℝ)≤1 by norm_num) (half_pos hR0) hDL
    rw [one_div_div] at hh
    exact hh.trans (div_le_div_of_nonneg_right hh3 hR0.le)
  · have hh := div_le_div_of_nonneg_left hB0 (show 0<R^2/4 by positivity) hDsq
    rw [div_div_eq_mul_div] at hh
    exact hh.trans (div_le_div_of_nonneg_right (by linarith only [hh6]) (sq_nonneg R))
  · have hh := div_le_div_of_nonneg_left (sq_nonneg B) (show 0<R^2/4 by positivity) hDsq
    rw [div_div_eq_mul_div] at hh
    exact hh.trans (div_le_div_of_nonneg_right (by linarith only [hh7]) (sq_nonneg R))
  · rw [hK,Nat.cast_add,Nat.cast_mul]
    have h := mul_le_mul_of_nonneg_right hh8 (Nat.cast_nonneg (α:=ℝ) K)
    change (K:ℝ)*B+(K:ℝ)≤_
    linarith only [h]
  · have h := literal_host_abs_degree_mean_upper G R E hR1 hE0 hN hEnergy
    have h0 : 0≤oneOrdinalScoreFactor s := by unfold oneOrdinalScoreFactor; positivity
    exact (mul_le_mul_of_nonneg_left h h0).trans (by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right hh9 (Real.sqrt_nonneg _))
  · rw [hK] at hRbill
    apply hRbill.trans
    have h10a : 16*B*(B+1)*((2*s+1:ℕ):ℝ)≤H := by
      have hh : 0≤27+24*E+4*E^2 := by positivity
      linarith only [hh10,hh]
    have h10b : 27+12*(2*E)+(2*E)^2≤H := by
      have hh : 0≤16*B*(B+1)*((2*s+1:ℕ):ℝ):=by positivity
      nlinarith only [hh10,hh]
    rw [mul_add H (K:ℝ) (Real.sqrt R), add_div]
    apply add_le_add
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h10a (Nat.cast_nonneg _)) (sq_nonneg R)
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h10b (Real.sqrt_nonneg _)) (sq_nonneg R)
  · have hh := div_le_div_of_nonneg_left (show (0:ℝ)≤4*B by positivity) (half_pos hR0) hDL
    rw [div_div_eq_mul_div] at hh
    change 4*B/D+q≤_
    have he := add_le_add hh hq
    rw [←add_div] at he
    exact he.trans (div_le_div_of_nonneg_right (by linarith only [hh11]) hR0.le)
  · push_cast; exact hh12
  · push_cast; exact hh13

#print axioms native_exact_marker_budget_from_population_energy
end
end JSP960.CriticalQuery.FixedSample

module

public import CriticalQueryActualLateNativeOrderedCountTV
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

def nativeLateWidth (R a η : ℝ) : ℕ := ⌈13*R^(a/2+2*η)⌉₊
def nativeLateRestarts (R a η : ℝ) : ℕ := ⌈9*R^(2*a-1+2*η)⌉₊

set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 1400000 in
theorem native_reference_good_exploration_calendar
    (R D a η δ ℓ : ℝ) (r K C W : ℕ)
    (hR : 2≤R) (ha : (3/4:ℝ)≤a) (ha' : a<4/5) (hη : 0≤η) (h14 : 14≤R^η)
    (hDL : R/2≤D) (hDU : D≤R) (hr : (r:ℝ)≤2*R)
    (hK : 0<K) (hKU : (K:ℝ)≤R^a) (hCW : C≤W+2) (hCount : K*(C+1)≤r)
    (hCη : (C:ℝ)+1≤R^η) (hδ : 0≤δ) (hδU : δ≤R^(-1/3+η))
    (hℓ : 0≤ℓ) (hℓK : ℓ≤(K:ℝ)) (hℓU : ℓ≤R^η)
    (hq : 0<D/(R^2-1)) (hq1 : D/(R^2-1)<1)
    (hCrit : |(r:ℝ)*(D/(R^2-1))-1|≤δ)
    (hExp : (r:ℝ)*Real.exp ((r:ℝ)*(D/(R^2-1))*(Real.exp 1-1)-C)≤R^(-3:ℝ)) :
    let q := D/(R^2-1)
    let U := nativeLateWidth R a η
    let J := nativeLateRestarts R a η
    (U:ℝ)≤R^(a/2+3*η) ∧ (J:ℝ)≤R^(2*a-1+3*η) ∧
    probability (pathLaw (cappedIntegerReference (W:=W) q hq hq1 C (literalReferenceRemaining r)) [] K)
      (fun a=>¬boundedCountCalendar K U J a)≤(2*((K:ℝ)+1))*Real.exp (-ℓ) := by
  dsimp only
  let q := D/(R^2-1)
  let U := nativeLateWidth R a η
  let J := nativeLateRestarts R a η
  let T := (r:ℝ)*Real.exp ((r:ℝ)*q*(Real.exp 1-1)-C)
  let M := ⌈δ/q⌉₊
  let Y := intervalThreshold ((C:ℝ)+1) 1 K ℓ
  let W0 := a/2+2*η
  let J0 := 2*a-1+2*η
  have hR0 : 0<R := by linarith
  have hR1 : 1≤R := by linarith
  have hD0 : 0≤D := (half_pos hR0).le.trans hDL
  have hW : 1≤R^W0 := Real.one_le_rpow hR1 (by unfold W0; linarith)
  have hJ : 1≤R^J0 := Real.one_le_rpow hR1 (by unfold J0; linarith)
  have hUp : (U:ℝ)≤14*R^W0 := by
    have h := Nat.ceil_lt_add_one (show 0≤13*R^W0 by positivity)
    change (U:ℝ)<13*R^W0+1 at h
    linarith only [h,hW]
  have hJp : (J:ℝ)≤10*R^J0 := by
    have h := Nat.ceil_lt_add_one (show 0≤9*R^J0 by positivity)
    change (J:ℝ)<9*R^J0+1 at h
    linarith only [h,hJ]
  have hUη : (U:ℝ)≤R^(a/2+3*η) := by
    have h := mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg hR0.le W0)
    exact hUp.trans (h.trans_eq (by rw [←Real.rpow_add hR0]; congr 1; unfold W0; ring))
  have hJη : (J:ℝ)≤R^(2*a-1+3*η) := by
    have h := mul_le_mul_of_nonneg_right ((show (10:ℝ)≤14 by norm_num).trans h14)
      (Real.rpow_nonneg hR0.le J0)
    exact hJp.trans (h.trans_eq (by rw [←Real.rpow_add hR0]; congr 1; unfold J0; ring))
  refine ⟨hUη,hJη,?_⟩
  obtain ⟨hM1,hM2⟩ := native_fifo_critical_root_budget R D δ hR hDL hδ
  obtain ⟨hq0,hq2,_,_⟩ := native_integer_reference_rate_bounds R D r hR hD0 hDU (Nat.cast_nonneg _) hr
  have hK0 : (0:ℝ)<K := by exact_mod_cast hK
  have hT0 : 0≤T := by unfold T; positivity
  have hc := native_calendar_width_root_power R K C δ q ℓ M T a η hR ha (by linarith) hη
    hK0 (Nat.cast_nonneg _) hδ hq0 hℓ (Nat.cast_nonneg _) hT0 hKU hCη hδU hq2 hℓU hM2 hExp
  dsimp only at hc
  have hcU := hc.2.1.trans (Nat.le_ceil (13*R^W0))
  have hcJ := hc.2.2.2.trans (Nat.le_ceil (9*R^J0))
  have hCast : ((K*(C+1):ℕ):ℝ)=(K:ℝ)*((C:ℝ)+1) := by push_cast; rfl
  exact reference_bounded_calendar_tail C r K M U J q hq hq1 hK hCW hCount δ 1 ℓ hδ
    (by norm_num) hCrit hM1 hℓ hℓK (by simpa only [one_mul] using hcU) (by simpa only [hCast,one_mul] using hcJ)

set_option linter.unnecessarySeqFocus false in
theorem native_marker_rate_room
    (R D a η : ℝ) (C B U : ℕ) (hR : 2≤R) (h2 : 2≤R^η)
    (hExponent : a/2+6*η≤1) (hDL : R/2≤D) (hDU : D≤R)
    (hC : (C:ℝ)≤R^η) (hB : (B:ℝ)≤R^η) (hU : (U:ℝ)≤R^(a/2+3*η)) :
    let q := D/(R^2-1)
    let β := ((C*U:ℕ):ℝ)*B/D
    ((C*U:ℕ):ℝ)*q≤1 ∧ 0≤β ∧ β≤1 := by
  dsimp only
  let q := D/(R^2-1)
  have hR0 : 0<R := by linarith
  have hR1 : 1≤R := by linarith
  have hD : 0<D := (half_pos hR0).trans_le hDL
  obtain ⟨_,hq,_,_⟩ := native_integer_reference_rate_bounds R D 0 hR hD.le hDU (by norm_num) (by positivity)
  have hCU := latePhysicalPowerMul R C U η (a/2+3*η) hR0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hC hU
  have hCUB := latePhysicalPowerMul R ((C:ℝ)*U) B (η+(a/2+3*η)) η hR0
    (by positivity) (Nat.cast_nonneg _) hCU hB
  have hCUB' : ((C:ℝ)*U)*B≤R^(a/2+5*η) := hCUB.trans_eq (by congr 1; ring)
  have hη : 0≤η := by
    by_contra h
    have hh := Real.rpow_le_rpow_of_exponent_le hR1 (show η≤0 by linarith)
    rw [Real.rpow_zero] at hh
    linarith
  have hCU' : (C:ℝ)*U≤R^(a/2+5*η) :=
    hCU.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith))
  have hm : (2/R)*R^(a/2+5*η)≤1 := by
    have h := mul_le_mul_of_nonneg_right h2 (by positivity : 0≤(1/R)*R^(a/2+5*η))
    have hh : R^η*(1/R*R^(a/2+5*η))=R^(a/2+6*η-1) := by
      calc
        _= (R^η*R^(a/2+5*η))/R := by ring
        _= _ := by
          rw [←Real.rpow_add hR0,show a/2+6*η-1=(η+(a/2+5*η))-1 by ring,
            Real.rpow_sub hR0,Real.rpow_one]
    rw [hh] at h
    have he := Real.rpow_le_rpow_of_exponent_le hR1 (show a/2+6*η-1≤0 by linarith)
    rw [Real.rpow_zero] at he
    convert h.trans he using 1 <;> ring
  refine ⟨?_,by positivity,?_⟩
  · have hh := mul_le_mul hq hCU' (by positivity : 0≤(C:ℝ)*U) (by positivity : 0≤2/R)
    push_cast
    rw [mul_comm]
    exact hh.trans hm
  · push_cast
    have hh := div_le_div_of_nonneg_left (show 0≤(C:ℝ)*U*B by positivity) (half_pos hR0) hDL
    have h := div_le_div_of_nonneg_right hCUB' (half_pos hR0).le
    exact hh.trans (h.trans (le_trans (le_of_eq (by ring)) hm))

#print axioms native_reference_good_exploration_calendar
#print axioms native_marker_rate_room
end
end JSP960.CriticalQuery.FixedSample

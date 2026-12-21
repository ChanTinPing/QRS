module

public import SATReverseConditionalSpine
public import SATReverseENNTwoEnd
@[expose] public section

/-! Authentic signed Möbius coefficients are regular on the whole
closed unit interval. In particular a zero frozen leaf is permitted. -/
noncomputable section
open scoped Classical ENNReal
open Filter Set MeasureTheory Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
open Response.SATModel.EnergyBridge.LeafMobius
namespace Response.SATModel.ReverseReport

def SpineSlot.Good (s : SpineSlot) : Prop :=
  0<s.2.2.1.val ∧ 0<s.2.2.2.val

theorem spine_slot_good_ae : ∀ᵐ s ∂spineSlotLaw,s.Good := by
  unfold spineSlotLaw
  apply Measure.ae_smul_measure
  exact Measure.quasiMeasurePreserving_snd.ae same_actual_arms_positive

theorem spine_slot_range (s : SpineSlot) (hs : s.Good) {x : ℝ} (hx : x∈Icc 0 1) :
    0<(physicalSignedSlot s.1 s.2).den x ∧
    (physicalSignedSlot s.1 s.2).eval x∈Icc 0 1 ∧
    (x<1 → (physicalSignedSlot s.1 s.2).eval x<1) := by
  rcases s with ⟨neg,b,A,D⟩
  change 0<A.val ∧ 0<D.val at hs
  let U := fieldU A.val D.val
  let V := fieldV A.val D.val
  let C := fieldC A.val D.val
  have hA : A.val∈Ioc 0 1 := ⟨hs.1,A.property.2⟩
  have hD : D.val∈Ioc 0 1 := ⟨hs.2,D.property.2⟩
  have hW := physical_fieldW_pos hA hD
  have hU := physical_fieldU_range hA hD
  have hV : V∈Ico 0 1 := by
    have h : V=fieldU D.val A.val := by unfold V fieldV fieldU fieldW; congr 1; ring
    rw [h]
    exact physical_fieldU_range hD hA
  have hC : 0≤C := div_nonneg (mul_nonneg hs.1.le hs.2.le) hW.le
  have hC' : C=1-U-V := by
    unfold C U V fieldC fieldU fieldV
    field_simp [hW.ne']
    unfold fieldW
    ring
  let t := x*b.val
  let N := 1-t*V
  have ht0 : 0≤t := mul_nonneg hx.1 b.property.1
  have htx : t≤x := mul_le_of_le_one_right hx.1 b.property.2
  have ht1 := htx.trans hx.2
  have hN : 0<N := sub_pos.mpr ((mul_le_of_le_one_left hV.1 ht1).trans_lt hV.2)
  have hPc : N-(U+t*C)=(1-U)*(1-t) := by rw [hC']; unfold N; ring
  have hP0 : 0≤U+t*C := add_nonneg hU.1 (mul_nonneg ht0 hC)
  have hP1 : U+t*C≤N := by
    rw [← sub_nonneg,hPc]
    exact mul_nonneg (sub_nonneg.mpr hU.2.le) (sub_nonneg.mpr ht1)
  have hP2 (hx' : x<1) : U+t*C<N := by
    rw [← sub_pos,hPc]
    exact mul_pos (sub_pos.mpr hU.2) (sub_pos.mpr (htx.trans_lt hx'))
  have hM0 : 0≤(1-t)*V := mul_nonneg (sub_nonneg.mpr ht1) hV.1
  have hM1 : (1-t)*V<N := by unfold N; linarith only [hV.2]
  have hdenP : (positiveSign U V C b.val).den x=N := by
    unfold positiveSign LeafMobius.den N t
    ring
  have hdenM : (negativeSign V b.val).den x=N := by
    unfold negativeSign LeafMobius.den N t
    ring
  cases neg
  · change 0<(positiveSign U V C b.val).den x ∧
      (positiveSign U V C b.val).eval x∈Icc 0 1 ∧
      (x<1 → (positiveSign U V C b.val).eval x<1)
    rw [hdenP,positiveSign_eval]
    exact ⟨hN,⟨div_nonneg hP0 hN.le,(div_le_one hN).mpr hP1⟩,
      fun hx' => (div_lt_one hN).mpr (hP2 hx')⟩
  · change 0<(negativeSign V b.val).den x ∧ (negativeSign V b.val).eval x∈Icc 0 1 ∧
      (x<1 → (negativeSign V b.val).eval x<1)
    rw [hdenM,negativeSign_eval]
    exact ⟨hN,⟨div_nonneg hM0 hN.le,((div_lt_one hN).mpr hM1).le⟩,
      fun _ => (div_lt_one hN).mpr hM1⟩

def spineGood : (n : ℕ) → Spine n → Prop
  | 0,_ => True
  | n+1,(s,a) => s.Good ∧ spineGood n a

theorem spineGood_ae (n : ℕ) : ∀ᵐ p ∂spineLaw n,spineGood n p := by
  induction n with
  | zero => exact Eventually.of_forall (fun _ => True.intro)
  | succ n ih =>
    change ∀ᵐ p ∂spineSlotLaw.prod (spineLaw n), p.1.Good ∧ spineGood n p.2
    exact (Measure.quasiMeasurePreserving_fst.ae spine_slot_good_ae).and
      (Measure.quasiMeasurePreserving_snd.ae ih)

def spineMobius : (n : ℕ) → Spine n → LeafMobius
  | 0,_ => LeafMobius.id
  | n+1,(s,a) => (spineMobius n a).comp (physicalSignedSlot s.1 s.2)

theorem spine_mobius_range (n : ℕ) (p : Spine n) (hp : spineGood n p) {x : ℝ}
    (hx : x∈Icc 0 1) :
    0<(spineMobius n p).den x ∧ (spineMobius n p).eval x∈Icc 0 1 := by
  induction n generalizing x with
  | zero => simpa only [spineMobius,LeafMobius.id,LeafMobius.den,LeafMobius.eval,
      zero_mul,zero_add,one_mul,add_zero,div_one] using
      (show 0<(1:ℝ) ∧ x∈Icc 0 1 from ⟨one_pos,hx⟩)
  | succ n ih =>
      rcases p with ⟨s,p⟩
      have hS := spine_slot_range s hp.1 hx
      have hR := ih p hp.2 hS.2.1
      change 0<((spineMobius n p).comp (physicalSignedSlot s.1 s.2)).den x ∧
        ((spineMobius n p).comp (physicalSignedSlot s.1 s.2)).eval x∈Icc 0 1
      rw [comp_den _ _ hS.1.ne',comp_eval _ _ hS.1.ne' hR.1.ne']
      exact ⟨mul_pos hR.1 hS.1,hR.2⟩

theorem spine_coupled_eq (n : ℕ) (p : Spine n) (hp : spineGood n p) (x : UnitInterval)
    (hx : x.val<1) :
    (spineMobius n p).eval x.val=(spineOut n x p).val ∧
    spineSquare n x p=ENNReal.ofReal ((spineMobius n p).slope x.val^2) := by
  induction n generalizing x with
  | zero => simp [spineMobius,spineOut,spineSquare,LeafMobius.id,LeafMobius.slope,LeafMobius.eval,LeafMobius.den]
  | succ n ih =>
      rcases p with ⟨s,p⟩
      let T := physicalSignedSlot s.1 s.2
      let y := physicalMarkedReport s.1 x s.2
      have hS := spine_slot_range s hp.1 x.property
      have hY : T.eval x.val=y.val := by
        have hh := actual_slot_mobius (x:=x) (b:=s.2.1) hp.1.1 hp.1.2 hx
        rcases s with ⟨neg,b,A,D⟩
        cases neg
        · exact hh.1
        · exact hh.2
      have hY' : y.val<1 := by rw [← hY]; exact hS.2.2 hx
      have hN := ih p hp.2 y hY'
      have hR := spine_mobius_range n p hp.2 hS.2.1
      change ((spineMobius n p).comp T).eval x.val=(spineOut n y p).val ∧
        ENNReal.ofReal (T.slope x.val^2)*spineSquare n y p =
          ENNReal.ofReal (((spineMobius n p).comp T).slope x.val^2)
      rw [comp_eval _ _ hS.1.ne' hR.1.ne',comp_slope _ _ hS.1.ne' hR.1.ne',hY,hN.1,hN.2,mul_pow,
        ENNReal.ofReal_mul (sq_nonneg _),mul_comm]
      exact ⟨rfl,rfl⟩

#print axioms spine_mobius_range
#print axioms spine_coupled_eq
end Response.SATModel.ReverseReport


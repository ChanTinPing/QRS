module

public import BookPrivateCavityLogTime
public import BookPrivateCavityLimit
public import BookPrivateCavityPositive
public import BookPrivateCavityStability
public import BookJointSurvivalCavityInterior
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory intervalIntegral Set
open scoped BigOperators
open JSP960.BookJointSurvival

variable {E T : Type*} [DecidableEq T] [Fintype E] [Fintype T]

abbrev Catalog.Mark (C : Catalog (E := E) (T := T)) := {i : E × T // i.2 ∈ C.offers i.1}

def Catalog.attachAt (C : Catalog (E := E) (T := T)) (e : E) :
    (C.offers e) ↪ C.Mark :=
  ⟨fun a => ⟨(e,a), a.2⟩, fun a b hab => by
    apply Subtype.ext
    exact congrArg (fun v : C.Mark => v.1.2) hab⟩

def Catalog.toPrivateIncidence (C : Catalog (E := E) (T := T))
    (hi : ∀ e a, a ∈ C.offers e →
      a ∈ C.offers (C.left e a) ∧ a ∈ C.offers (C.right e a)) :
    PrivateIncidence E C.Mark C.Mark where
  faces e := (C.offers e).attach.map (C.attachAt e)
  left v := C.left v.1.1 v.1.2
  right v := C.right v.1.1 v.1.2
  selfMark v := v
  leftMark v := ⟨(C.left v.1.1 v.1.2, v.1.2), (hi _ _ v.2).1⟩
  rightMark v := ⟨(C.right v.1.1 v.1.2, v.1.2), (hi _ _ v.2).2⟩
  markLeft v := C.left v.1.1 v.1.2
  markRight v := C.right v.1.1 v.1.2
  markLeftChild v := ⟨(C.left v.1.1 v.1.2, v.1.2), (hi _ _ v.2).1⟩
  markRightChild v := ⟨(C.right v.1.1 v.1.2, v.1.2), (hi _ _ v.2).2⟩

omit [DecidableEq T] [Fintype E] [Fintype T] in
theorem toPrivateIncidence_card (C : Catalog (E := E) (T := T))
    (hi : ∀ e a, a ∈ C.offers e →
      a ∈ C.offers (C.left e a) ∧ a ∈ C.offers (C.right e a)) (e : E) :
    ((C.toPrivateIncidence hi).faces e).card = (C.offers e).card := by
  simp [Catalog.toPrivateIncidence]

noncomputable def normalizedFinalTime (D : ℝ) : ℝ := Real.log (1+2*D) / 2

theorem normalizedFinalTime_pos {D : ℝ} (hD : 0 < D) : 0 < normalizedFinalTime D :=
  div_pos (Real.log_pos (by linarith)) (by norm_num)

theorem thinTime_zero (D : ℝ) : thinTime D 0 = 0 := by simp [thinTime]

theorem thinTime_final {D : ℝ} (hD : 0 < D) : thinTime D (normalizedFinalTime D) = 1 := by
  rw [thinTime, normalizedFinalTime, show 2 * (Real.log (1 + 2 * D) / 2) =
    Real.log (1 + 2 * D) by ring, Real.exp_log (by linarith)]
  field_simp
  ring

theorem thinTime_inside {D s : ℝ} (hD : 0 < D) (hs : s ∈ Ioo 0 (normalizedFinalTime D)) :
    thinTime D s ∈ Ioo (0 : ℝ) 1 := by
  have hpos : 1 < Real.exp (2 * s) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith [hs.1])
  have hlt : Real.exp (2 * s) < 1 + 2 * D := by
    rw [← Real.exp_log (show 0 < 1 + 2 * D by linarith)]
    exact Real.exp_lt_exp.mpr (by have hh := hs.2; unfold normalizedFinalTime at hh; linarith)
  exact ⟨div_pos (by linarith) (by positivity),
    (div_lt_one (show 0 < 2 * D by positivity)).2 (by linarith)⟩

noncomputable def incZ (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow, (E × T) → ℝ)) (D s : ℝ) (e : E) : ℝ :=
  C.logRatio (extendMap M) D e s

noncomputable def incU (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow, (E × T) → ℝ)) (D s : ℝ) (i : C.Mark) : ℝ :=
  extendMap M i.1.1 i.1.2 (thinTime D s)

theorem true_incidence_directed_deriv (C : Catalog (E := E) (T := T))
    (hi : ∀ e a, a ∈ C.offers e →
      a ∈ C.offers (C.left e a) ∧ a ∈ C.offers (C.right e a))
    (M : C(ClockWindow, (E × T) → ℝ)) (hM : Filter.Tendsto C.depthMap Filter.atTop (nhds M))
    {D s : ℝ} (hD : 0 < D) (hs : s ∈ Ioo 0 (normalizedFinalTime D))
    (hV : C.pairedOnUnit (extendMap M)) (i : C.Mark) :
    HasDerivAt (fun s => incU C M D s i)
      ((C.toPrivateIncidence hi).inside D (incZ C M D) (incU C M D) i s) s := by
  have hx := thinTime_inside hD hs
  have hb (e : E) (a : T) := limitHit_bounds C M hM ⟨thinTime D s, hx.1.le, hx.2.le⟩ e a
  have hpos (e : E) : 0 < C.survive (extendMap M) e (thinTime D s) := by
    apply Finset.prod_pos
    exact fun a _ => sub_pos.mpr ((hb e a).2.trans_lt hx.2)
  have hnz (e : E) (a : T) : 1 - extendMap M e a (thinTime D s) ≠ 0 :=
    (sub_pos.mpr ((hb e a).2.trans_lt hx.2)).ne'
  have hd := logTime_hit_deriv_local C (extendMap M) (continuous_extendMap M) hD.ne'
    i.1.1 i.1.2 s (pairedOnUnit.eventually_eq hV _ _ hx)
    (hi _ _ i.2).1 (hi _ _ i.2).2 (hnz _ _) (hnz _ _) (hpos _) (hpos _)
  convert hd using 1 <;> try rfl
  unfold PrivateIncidence.inside cavityChildWeight incZ incU Catalog.toPrivateIncidence
  ring

theorem true_incidence_root_deriv (C : Catalog (E := E) (T := T))
    (hi : ∀ e a, a ∈ C.offers e →
      a ∈ C.offers (C.left e a) ∧ a ∈ C.offers (C.right e a))
    (M : C(ClockWindow, (E × T) → ℝ)) (hM : Filter.Tendsto C.depthMap Filter.atTop (nhds M))
    {D s : ℝ} (hD : 0 < D) (hs : s ∈ Ioo 0 (normalizedFinalTime D))
    (hV : C.pairedOnUnit (extendMap M)) (e : E) :
    HasDerivAt (fun s => incZ C M D s e)
      (1-(∑ v ∈ (C.toPrivateIncidence hi).faces e,
        cavityFaceWeight (incZ C M D s ((C.toPrivateIncidence hi).left v))
          (incZ C M D s ((C.toPrivateIncidence hi).right v))
          (incU C M D s ((C.toPrivateIncidence hi).selfMark v))
          (incU C M D s ((C.toPrivateIncidence hi).leftMark v))
          (incU C M D s ((C.toPrivateIncidence hi).rightMark v)))/D) s := by
  have hx := thinTime_inside hD hs
  have hb (e : E) (a : T) := limitHit_bounds C M hM ⟨thinTime D s, hx.1.le, hx.2.le⟩ e a
  have hpos (e : E) : 0 < C.survive (extendMap M) e (thinTime D s) := by
    apply Finset.prod_pos
    exact fun a _ => sub_pos.mpr ((hb e a).2.trans_lt hx.2)
  have hnz (e : E) (a : T) (_ : a ∈ C.offers e) : 1 - extendMap M e a (thinTime D s) ≠ 0 :=
    (sub_pos.mpr ((hb e a).2.trans_lt hx.2)).ne'
  have hd := logTime_ratio_deriv_local C (extendMap M) (continuous_extendMap M) hD.ne'
    e s (fun a _ => pairedOnUnit.eventually_eq hV _ _ hx)
    (hi e) hnz hpos
  convert hd using 1 <;> try rfl
  simp only [Catalog.toPrivateIncidence, Finset.sum_map, Catalog.attachAt,
    cavityFaceWeight, incZ, incU]
  let g (a : T) := Real.exp (C.logRatio (extendMap M) D (C.left e a) s +
      C.logRatio (extendMap M) D (C.right e a) s) /
      ((1 - extendMap M e a (thinTime D s)) * (1 - extendMap M (C.left e a) a (thinTime D s)) *
        (1 - extendMap M (C.right e a) a (thinTime D s)))
  change 1 - (∑ a ∈ (C.offers e).attach, g a.1) / D = 1 - D⁻¹ * ∑ a ∈ C.offers e, g a
  rw [Finset.sum_attach (C.offers e) g]
  ring


theorem extendMap_survive_positive (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow, (E × T) → ℝ)) (hM : Filter.Tendsto C.depthMap Filter.atTop (nhds M))
    (hV : C.pairedOnUnit (extendMap M))
    (hchild : ∀ e a, a ∈ C.offers e → ((C.offers (C.left e a)).erase a).Nonempty)
    (e : E) (t : ℝ) : 0 < C.survive (extendMap M) e t := by
  have hh (e : E) (a : T) : extendMap M e a t = extendMap M e a (clipTime t : ℝ) := by
    unfold extendMap
    rw [clipTime_of_mem (clipTime t).2]
  unfold Catalog.survive
  simp_rw [hh]
  exact hV.survive_pos_on_unit (continuous_extendMap M)
    (fun e a t ht => limitHit_bounds C M hM ⟨t,ht⟩ e a) hchild e (clipTime t).2

theorem extendMap_hit_lt_one (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow, (E × T) → ℝ)) (hM : Filter.Tendsto C.depthMap Filter.atTop (nhds M))
    (hV : C.pairedOnUnit (extendMap M))
    (hchild : ∀ e a, a ∈ C.offers e → ((C.offers (C.left e a)).erase a).Nonempty)
    (i : C.Mark) (t : ℝ) : extendMap M i.1.1 i.1.2 t < 1 := by
  have hh : extendMap M i.1.1 i.1.2 t = extendMap M i.1.1 i.1.2 (clipTime t : ℝ) := by
    unfold extendMap
    rw [clipTime_of_mem (clipTime t).2]
  rw [hh]
  rcases lt_or_eq_of_le (clipTime t).2.2 with ht' | ht'
  · exact (limitHit_bounds C M hM (clipTime t) _ _).2.trans_lt ht'
  · rw [ht']
    exact hV.hit_lt_one_at_end (continuous_extendMap M)
      (fun e a t ht => limitHit_bounds C M hM ⟨t,ht⟩ e a) _ _ (hchild _ _ i.2)

theorem true_cavity_logtime_stable (C : Catalog (E := E) (T := T))
    (hi : ∀ e a, a ∈ C.offers e →
      a ∈ C.offers (C.left e a) ∧ a ∈ C.offers (C.right e a))
    (hchild : ∀ e a, a ∈ C.offers e → ((C.offers (C.left e a)).erase a).Nonempty)
    (M : C(ClockWindow, (E × T) → ℝ)) (hM : Filter.Tendsto C.depthMap Filter.atTop (nhds M))
    (hV : C.pairedOnUnit (extendMap M))
    {D r δ B P : ℝ} (hD : 0 < D) (hr0 : 0 < r) (hr : r ≤ 1/4)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hE : ∀ s ∈ Icc 0 (normalizedFinalTime D),
      ‖NormedSpace.exp ((-s) • (C.toPrivateIncidence hi).transition D)‖ ≤ P)
    (hCount : ∀ e, ((C.offers e).card : ℝ)/D ≤ B)
    (hForce : ∀ e, |1 - ((C.offers e).card : ℝ)/D| ≤ δ)
    (hSmall : P * normalizedFinalTime D *
        (δ + B * (3 * (8 * normalizedFinalTime D / D) + 400 * r^2)) +
        8 * normalizedFinalTime D / D < r) :
    ∀ s ∈ Icc 0 (normalizedFinalTime D),
      ‖incZ C M D s‖ + ‖incU C M D s‖ ≤ P * normalizedFinalTime D *
        (δ + B * (3 * (8 * normalizedFinalTime D / D) + 400 * r^2)) +
        8 * normalizedFinalTime D / D := by
  let A := C.toPrivateIncidence hi
  let Z := incZ C M D
  let U := incU C M D
  have htime : Continuous (thinTime D) := by unfold thinTime; fun_prop
  have hZc : Continuous Z := by
    apply continuous_pi
    intro e
    have hq : Continuous (C.survive (extendMap M) e) :=
      continuous_finsetProd _ fun j _ => continuous_const.sub (continuous_extendMap M e j)
    exact ((hq.comp htime).log (fun s =>
      (extendMap_survive_positive C M hM hV hchild e (thinTime D s)).ne')).add continuous_id
  have hUc : Continuous U :=
    continuous_pi fun i => (continuous_extendMap M i.1.1 i.1.2).comp htime
  have hZ0 : Z 0 = 0 := by
    ext e
    simp [Z, incZ, Catalog.logRatio, Catalog.survive, thinTime_zero, hV.hit_zero]
  have hU0 : U 0 = 0 := by
    ext i
    simp [U, incU, thinTime_zero, hV.hit_zero]
  have hnu (i : C.Mark) (s : ℝ) : 1 - U s i ≠ 0 :=
    (sub_pos.mpr (extendMap_hit_lt_one C M hM hV hchild i (thinTime D s))).ne'
  have hcU (i : C.Mark) : Continuous (fun s => 1 - U s i) :=
    continuous_const.sub ((continuous_apply i).comp hUc)
  have hcZ (e : E) : Continuous (fun s => Z s e) := (continuous_apply e).comp hZc
  have hcontInside (i : C.Mark) : Continuous (A.inside D Z U i) := by
    unfold PrivateIncidence.inside cavityChildWeight
    apply Continuous.div_const
    apply Continuous.div
    · exact Real.continuous_exp.comp ((hcZ _).add (hcZ _))
    · exact (hcU _).mul (hcU _)
    · exact fun s => mul_ne_zero (hnu _ s) (hnu _ s)
  have hcontForce : Continuous (fun s => A.forcing D (Z s) (U s)) := by
    apply continuous_pi
    intro e
    unfold PrivateIncidence.forcing
    apply continuous_const.sub
    apply Continuous.div_const
    apply continuous_finsetSum
    intro v _
    apply Continuous.sub
    · change Continuous (fun s => Real.exp (Z s (A.left v) + Z s (A.right v)) /
        ((1 - U s (A.selfMark v)) * (1 - U s (A.leftMark v)) * (1 - U s (A.rightMark v))))
      apply Continuous.div
      · exact Real.continuous_exp.comp ((hcZ _).add (hcZ _))
      · exact ((hcU _).mul (hcU _)).mul (hcU _)
      · exact fun s => mul_ne_zero (mul_ne_zero (hnu _ s) (hnu _ s)) (hnu _ s)
    · exact (continuous_const.add (hcZ _)).add (hcZ _)
  apply private_cavity_stability_of_interior_derivatives A Z U hD hr0 hr hδ hB hP
    (normalizedFinalTime_pos hD).le hZc hUc hZ0 hU0 hE
  · simpa [A, toPrivateIncidence_card] using hCount
  · simpa [A, toPrivateIncidence_card] using hForce
  · intro s hs
    apply hasFDerivAt_pi''
    intro e
    convert (true_incidence_root_deriv C hi M hM hD hs hV e).hasFDerivAt using 1; rfl


  · intro s hs i
    exact true_incidence_directed_deriv C hi M hM hD hs hV i
  · intro t _ i
    exact (hcontInside i).intervalIntegrable _ _
  · intro t _
    let +nondep : NormedAlgebra ℚ ((E → ℝ) →L[ℝ] (E → ℝ)) :=
      NormedAlgebra.restrictScalars ℚ ℝ _
    have he : Continuous (fun s : ℝ => NormedSpace.exp ((-(t-s)) • A.transition D)) :=
      NormedSpace.exp_continuous.comp (by fun_prop)
    exact (he.clm_apply hcontForce).intervalIntegrable _ _
  · exact hSmall

theorem terminal_cavity_calibration (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow, (E × T) → ℝ)) (hM : Filter.Tendsto C.depthMap Filter.atTop (nhds M))
    (hV : C.pairedOnUnit (extendMap M))
    (hchild : ∀ e a, a ∈ C.offers e → ((C.offers (C.left e a)).erase a).Nonempty)
    (e : E) {D ε : ℝ} (hD : 0 < D) (he1 : ε ≤ 1)
    (he : ‖incZ C M D (normalizedFinalTime D)‖ ≤ ε) :
    |C.survive (extendMap M) e 1 / benchmark D 1 - 1| ≤ 2 * ε := by
  let S := normalizedFinalTime D
  let z := incZ C M D S e
  have hq : 0 < C.survive (extendMap M) e 1 := extendMap_survive_positive C M hM hV hchild e 1
  have hbase : 0 < benchmark D 1 := benchmark_pos hD.le (by norm_num)
  have hz : |z| ≤ ε := (by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (incZ C M D S) e).trans he)
  have hratio : C.survive (extendMap M) e 1 / benchmark D 1 = Real.exp z := by
    dsimp [z, incZ, Catalog.logRatio, S]
    rw [show thinTime D (normalizedFinalTime D) = 1 from thinTime_final hD,
      Real.exp_add, Real.exp_log hq,
      benchmark_eq_exp (show 0 < 1 + 2 * D * 1 by linarith),
      normalizedFinalTime, mul_one, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [hratio]
  have h := Real.exp_bound (hz.trans he1) (n := 1) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  linarith

end JSP960.BookPrivateCavity


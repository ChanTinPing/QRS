module

public import ZigzagPosMomTagShift
@[expose] public section

/-! The absolute edge error in the shifted log ratio. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b : ℕ}

def forceCount (b : ℕ) (R : ER.Edges x) :=
  (forcedTags R (univ : Finset (Label x b)) (fun s => inside s.val)).card

def shiftCost (x b : ℕ) (t Z Θ : ℝ) := 2*(x:ℝ)*b*edgeCap x b t+
  (x:ℝ)^2*(edgeCap x b t*(Θ+2*edgeCap x b Z))

def tagDrift (m J F t : ℝ) := t*m-(1-exp (-t))*(m-J)-t*F

theorem shift_square (θ u v d B : ℝ) (du : |u-v| ≤ d)
    (hu : |θ+2*u| ≤ B) (hv : |θ+2*v| ≤ B) :
    |(θ+2*u)^2 - (θ+2*v)^2| ≤ 4*d*B := by
  rw [sq_sub_sq,show θ+2*u-(θ+2*v)=2*(u-v) by ring,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have e := (abs_add_le ..).trans (add_le_add hu hv)
  exact (mul_le_mul e (mul_le_mul_of_nonneg_left du (by norm_num))
      (by positivity) (by linarith [abs_nonneg (θ+2*u)])).trans_eq (by ring)

set_option maxHeartbeats 900000 in
theorem shift_error {R : ER.Edges x} {θ : EdgeField x} {γ : Label x b → ℝ} {t Z Θ : ℝ}
    (leg : R ⊆ ER.pairs x) (size : (R.card:ℝ) ≤ 2*(x:ℝ)*b)
    (hb : 2 ≤ b) (hx : b ≤ x) (tn : 0 ≤ t) (zn : 0 ≤ Z) (en : 0 ≤ Θ)
    (field : ∀ e ∈ ER.pairs x, |θ e| ≤ Θ)
    (gn : ∀ s, 0 ≤ γ s) (tag : ∀ s, probTag γ s+t ≤ Z) :
    |t*expected x b + taggedEffectiveExponent R θ (fun i => γ i+t) -
      taggedEffectiveExponent R θ γ -
      tagDrift (expected x b) (fairIntensity (probTag γ)) (forceCount b R) t| ≤
        shiftCost x b t Z Θ := by
  let u := fairEdgeIntensity (probTag (fun i => γ i+t))
  let v := fairEdgeIntensity (probTag γ)
  let B := Θ+2*edgeCap x b Z
  let d := edgeCap x b t
  have dn : 0 ≤ d := by unfold d edgeCap expected; positivity
  have bn : 0 ≤ B := by unfold B edgeCap expected; positivity
  have e (i : Fin x × Fin x) (hi : i ∈ ER.pairs x) : |u i-v i| ≤ d :=
    shift_edge gn tn hi hb hx
  have z (s : Label x b) : |probTag γ s| ≤ Z := by
    have p : 0 ≤ probTag γ s := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (gn s)))
    rw [abs_of_nonneg p]
    linarith [tag s]
  have z' (s : Label x b) : |probTag (fun i => γ i+t) s| ≤ Z := by
    have p : 0 ≤ probTag (fun i => γ i+t) s :=
      sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg (gn s) tn)))
    rw [abs_of_nonneg p]
    linarith [(abs_le.mp (shift_change gn tn s)).2,tag s]
  have bound {w : Label x b → ℝ} (a : ∀ s, |w s| ≤ Z)
      (i : Fin x × Fin x) (hi : i ∈ ER.pairs x) :
      |θ i+2*fairEdgeIntensity w i| ≤ B := by
    refine (abs_add_le ..).trans (add_le_add (field i hi) ?_)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (edgeCap_le a zn hi hb hx) (by norm_num)
  have forced : |(∑ i ∈ R, (θ i/2+u i))-(∑ i ∈ R, (θ i/2+v i))| ≤ 2*(x:ℝ)*b*d := by
    rw [← sum_sub_distrib]
    simp_rw [add_sub_add_left_eq_sub]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i hi => e i (leg hi)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right size dn
  have quad : |(∑ i ∈ ER.pairs x, (θ i+2*u i)^2)-(∑ i ∈ ER.pairs x, (θ i+2*v i)^2)| ≤
      (x:ℝ)^2*(4*d*B) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i hi =>
      shift_square _ _ _ _ _ (e i hi) (bound z' i hi) (bound z i hi)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((pair_count_upper x).trans (by nlinarith)) (by positivity)
  unfold taggedEffectiveExponent
  change |t*expected x b + (_ - _ - fairIntensity (probTag (fun i => γ i+t)) -
      (∑ i ∈ R, (θ i/2+u i))+(∑ i ∈ ER.pairs x, (θ i+2*u i)^2)/8) -
      (_ - _ - fairIntensity (probTag γ) - (∑ i ∈ R, (θ i/2+v i))+
        (∑ i ∈ ER.pairs x, (θ i+2*v i)^2)/8) - _| ≤ _
  rw [shift_intensity,sum_add_distrib,sum_const,nsmul_eq_mul]
  unfold tagDrift forceCount shiftCost
  change _ ≤ 2*(x:ℝ)*b*d + (x:ℝ)^2*(d*B)
  have p : 0 ≤ (x:ℝ)^2*d*B := by positivity
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp forced).2,(abs_le.mp quad).1,p],
    by linarith only [(abs_le.mp forced).1,(abs_le.mp quad).2,p]⟩

#print axioms shift_error
end CountGate

end Response.Zigzag.Replica.FibreRepair

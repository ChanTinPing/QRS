module

public import CriticalQueryTrueResidualForestChordLocalOdds
public import CriticalQueryTrueResidualForestBound
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section

lemma forest_clip_le_one (a b : ℝ) : forestClippedLogError a b≤1 := by
  unfold forestClippedLogError
  split
  · exact min_le_left _ _
  · exact le_rfl

/-- Pay a single changed edge by the common hole odds and the shape error,
rather than charging all absent pairs. `C` encodes the same exact
exterior-label normalization on both sides. -/
theorem forest_one_edit_clip (a b C i1 i2 q p N D E : ℝ) (e1 e2 : ℕ)
    (hC : 0<C) (h1 : 0 < i1) (h2 : 0 < i2) (hq : 0<q)
    (ha : a=C*i1/q^e1) (hb : b=C*i2/q^e2)
    (hedge : |(e2:ℝ)-e1|≤1)
    (hLocal : |Real.log ((i2/q^e2)/(i1/q^e1)) -
      ((e2:ℝ)-e1)*Real.log ((D/N)/(1-p)/q)|≤E) :
    forestClippedLogError a b≤(|Real.log ((D/N)/(1-p)/q)|+E)^2 := by
  have hapos : 0<a := ha.symm ▸ div_pos (mul_pos hC h1) (pow_pos hq _)
  have hbpos : 0<b := hb.symm ▸ div_pos (mul_pos hC h2) (pow_pos hq _)
  rw [forestClippedLogError,ite_eq_left ⟨hapos,hbpos⟩]
  refine (min_le_right _ _).trans ?_
  have hr : b/a=(i2/q^e2)/(i1/q^e1) := by
    rw [ha,hb,show C*i2/q^e2=C*(i2/q^e2) by rw [mul_div_assoc],
      show C*i1/q^e1=C*(i1/q^e1) by rw [mul_div_assoc]]
    exact mul_div_mul_left _ _ hC.ne'
  have hh : |Real.log a-Real.log b|≤|Real.log ((D/N)/(1-p)/q)|+E := by
    rw [abs_sub_comm,←Real.log_div hbpos.ne' hapos.ne',hr]
    set d := ((e2:ℝ)-e1)*Real.log ((D/N)/(1-p)/q)
    have he : Real.log ((i2/q^e2)/(i1/q^e1))=
      (Real.log ((i2/q^e2)/(i1/q^e1))-d)+d := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    have hda : |d|≤|Real.log ((D/N)/(1-p)/q)| := by
      rw [show |d| = |(e2:ℝ)-e1| * |Real.log ((D/N)/(1-p)/q)| by exact abs_mul _ _]
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hedge (abs_nonneg _))
    linarith only [hLocal,hda]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

omit [Fintype β] in
/-- Conditioning a uniform physical labeling on an exterior contributes
its exact fiber cardinal; all reference weighting stays in the denominator. -/
theorem forest_uniform_exterior_mass_card
    (P : FiniteLaw Ω) (F : Ω→α) (X : α→α→Ω→β) (q : FiniteLaw α)
    (c : ℝ) (hUniform : ∀ ω,P.mass ω=c) (x y : α) (z : β) :
    exteriorRootMass P F X q x y z =
      c*(Nat.card {ω : Ω // F ω=x ∧ X x y ω=z}:ℝ)/q.mass x := by
  classical
  unfold exteriorRootMass
  have hCard : Nat.card {ω : Ω // F ω=x ∧ X x y ω=z}=
      (univ.filter (fun ω=>F ω=x ∧ X x y ω=z)).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  rw [hCard]
  simp only [hUniform,←sum_filter,sum_const,nsmul_eq_mul,mul_comm c]

/-- Source-averaged energy with independent accounting of bad switch fibers.
The bad event need not be a measurable function of the forest shape. -/
theorem forest_latent_guarded_energyTV
    (P : FiniteLaw Ω) (F : Ω→α) (X : α→α→Ω→β)
    (q : FiniteLaw α) (hq : ∀ x,0<q.mass x) (K : α→α→ℝ) (M : ℝ)
    (hK : ∀ x y,0≤K x y) (hM : 0≤M)
    (hRev : ∀ x y,q.mass x*K x y=q.mass y*K y x)
    (hPoincare : ∀ f : α→ℝ, finiteVariance q f≤(M/2)*∑ x,∑ y,q.mass x*K x y*(f x-f y)^2)
    (good : Ω→α→Prop) [DecidableRel good] (err : Ω→α→ℝ)
    (hGood : ∀ ω y, good ω y →
      forestExteriorClippedLog P F X q (F ω) y (X (F ω) y ω)≤(err ω y)^2) :
    EventTVBound (mapLaw P F).mass q.mass
      (√(2*M*(mean P (fun ω => ∑ y,K (F ω) y*
        (if good ω y then (err ω y)^2 else 1))))) := by
  have hBase := forest_latent_clipped_eventTV P F X q hq K M hK hM hRev hPoincare
  refine fun A=> (hBase A).trans ?_
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hM)
  unfold mean
  apply sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (P.nonneg ω)
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ (hK _ _)
  split
  · exact hGood _ _ ‹good ω y›
  · exact forest_clip_le_one _ _

end
end JSP960.CriticalQuery.Predictable


module

public import ERReportNominalPrior
public import ERReportOldBandTail
public import ERBandUniform
@[expose] public section

/-! The real shortened guard is uniformly cheap over all supported
physical public nominations. It pays a fixed public type floor only. -/
open scoped Classical Topology BigOperators
open Filter Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph hiding Slots
open Response.SATGraph.Pairing Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A] {d : ℝ} (hd : 0 < d) {l k : ℕ}
    (stars : Stars l A k) (rev : A → A)

set_option maxHeartbeats 1250000 in
theorem actual_nominal_old_band_uniform :
    ∀ᶠ i in atTop, ∀ j n t H : ℕ,
      j ≤ N d l i → n ≤ j*B l → 0 < n →
      ∀ (b : Buffer hd stars rev j (n+t) H (radius i))
        (r : Slots (j*B l)) (z : Z l)
        (R : Finset (Slots (j*B l))) (_hr : r ∈ R) (_e : Fin t ≃ SiblingSlots R r),
    let T := fun x => actualTagOnPublic r (b.trial.label x) =
      (⟨z,nominalPortAddress r z⟩ : ERPublicSlotType l)
    bad (prefixLaw (after b.trial.q (keep T)) b.trial.requests n)
      (oldBandEvent (rev:=rev) R b.trial.words b.trial.requests (radius i+(t+1:ℕ))) ≤
    lossTail A i / actualPublicDegreeFloor hd l := by
  filter_upwards [exposure_uniform hd A l] with i hExpo
  intro j n t H hj hn hn' b r z R hr e
  let T : Input l A k j → Prop := fun x => actualTagOnPublic r (b.trial.label x) =
    (⟨z,nominalPortAddress r z⟩ : ERPublicSlotType l)
  let q := prob b.trial.q (keep T)
  let S := (Fintype.card A:ℝ) * (2*SATGraph.risk j (2*B l) (radius i))
  let D := (Fintype.card A:ℝ) * (2*SATGraph.risk n 2 (radius i))
  let c := actualPublicDegreeFloor hd l
  have hc : 0 < c := actual_public_degree_floor_pos hd l
  have qid : q = (tag hd l).w z := actual_nominal_guard_prior hd l b r z
  have qlo : c ≤ q := qid ▸ actual_public_degree_floor_le hd l z
  have hq : 0 < q := hc.trans_le qlo
  have qmax : q ≤ 1 := (Pins.mem _ _).2
  have hD : 0 ≤ D := by unfold D SATGraph.risk; positivity
  have guard := typed_old_band_failure b T R r hr e hn' hq
  change _ ≤ lossTail A i/c
  refine guard.trans ?_
  change S/q+D ≤ _
  have first : S/q+D ≤ (S+D)/q := by
    rw [add_div]
    exact add_le_add le_rfl ((le_div_iff₀ hq).2 (mul_le_of_le_one_right hD qmax))
  have expo : S+D ≤ lossTail A i := hExpo j n hj hn b.blocks hn'
  have non : 0 ≤ lossTail A i := by unfold lossTail; positivity
  exact first.trans ((div_le_div_of_nonneg_right expo hq.le).trans (div_le_div_of_nonneg_left non hc qlo))

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actual_nominal_old_band_uniform

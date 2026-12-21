module

-- Unverified source: no atom at an actual horizon; sentinel 2 is allowed.
public import TrueFourCycleNativeConePortPack
@[expose] public section

/-! The measured native selected lifetime is either one actual
private-coordinate clock or the far sentinel 2. It therefore has no
atom at any time below 2, even though the full law has a sentinel atom. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem native_effective_port_life_no_atom_below_two
    {g : Graph} {os : List Offer} {B : ℕ} (ban : Finset Offer) (d : ℕ) (e : HostEdge g)
    {t : ℝ} (ht : t<2) :
    (nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d e) ({t}:Set ℝ) = 0 := by
  let O := Address Unit g (trimOffers os ban) B
  let μ : Measure (O→ℝ) := Measure.pi (fun _ : O=>clockMeasure)
  let die := effectivePortLifeOnBlock (os:=os) (B:=B) ban e d
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hM : Measurable die := measurable_effective_port_life_on_block ban e d
  have hne : ∀ᵐ f ∂μ,∀ a : O,f a≠t := by
    rw [Filter.eventually_all]
    intro a
    rw [ae_iff]
    simp only [not_not]
    change μ (Function.eval a ⁻¹' ({t}:Set ℝ))=0
    exact Measure.pi_eval_preimage_null _ (by simp [clockMeasure])
  have hAvoid : ∀ᵐ f ∂μ,die f≠t := by
    filter_upwards [hne] with f hf
    let get : EffectiveScopedBase g os B ban→ℝ := fun
      | .inl _ => 0
      | .inr (_,a) => f a
    have h0 : die f=effectivePortLife ban get e d := rfl
    intro hEq
    have hm : t∈insert 2 (effectivePortKillerMarks ban get e d) := by
      rw [←hEq,h0]
      exact Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with h2|hm
    · exact ht.ne h2
    · obtain ⟨a,_,ha,_⟩ := (effective_port_killer_membership ban get e d t).mp hm
      exact hf a ha
  unfold nativeEffectivePortLifeLaw
  change μ.map die ({t}:Set ℝ) = 0
  rw [Measure.map_apply hM (measurableSet_singleton t)]
  have hSet : die ⁻¹' ({t}:Set ℝ) = {f | ¬ die f ≠ t} := by ext f; simp
  rw [hSet]
  exact ae_iff.mp hAvoid

#print axioms native_effective_port_life_no_atom_below_two
end
end JSP960.TrueFourCycle

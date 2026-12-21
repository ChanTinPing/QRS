module

public import TrueFourCycleNativeLateMixedCellAdmission
@[expose] public section

/-! Translate a paid event on the original tape into the
restricted split-coordinate measure, without dividing by the
probability of the fixed old transcript. The paid event itself
may be an arbitrary subset. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookJointSurvival
open JSP960.BookPrivateCavity Set MeasureTheory
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O R P I : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

theorem measurable_paid_chamber_of_bank
    [DecidableEq O] [Fintype R] (read : Finset O) (old : Finset (Fin m))
    (addr : I→Address R g os B) (fuel : I→ℕ)
    (oldPin : ({o : O // o∈read}→ℝ)→({j : Fin m // j∈old}→ℝ))
    (hOld : Measurable oldPin)
    (key : P⊕(Σ i : I,{z // z∈Cone (addr i)})↪{o : O // o∉read})
    (slot : I→P) [Countable I] :
    let L := {o : O // o∈read}→ℝ
    let N := {o : O // o∉read}→ℝ
    let pin (z : L×N) (p : P) := z.2 (key (.inl p))
    let S := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m=>ℝ) (fun j=>j∈old)
    -- The chronological fresh slots themselves are specified independently
    -- of which slot each side cone uses as its time horizon.
    ∀ pinAt : {j : Fin m // j∉old}→P,
    let t (z : L×N) := S.symm (oldPin z.1,pin z∘pinAt)
    MeasurableSet {z : L×N | (StrictMono (t z) ∧ ∀ j,t z j∈Icc (0:ℝ) 1) ∧
      ∀ i : I,(fun w : {u // u∈Cone (addr i)}=>z.2 (key (.inr ⟨i,w⟩)))∈
        freshCandidateConeMass (addr i) (fuel i) (pin z (slot i))} := by
  classical
  intro L N pin S pinAt t
  have hP (p : P) : Measurable (fun z=>pin z p) := (measurable_pi_apply _).comp measurable_snd
  have hT : Measurable t :=
    S.symm.measurable.comp ((hOld.comp measurable_fst).prodMk (measurable_pi_lambda _ fun j=>hP (pinAt j)))
  have hL (j : Fin m) : Measurable (fun z=>t z j) := (measurable_pi_apply _).comp hT
  change MeasurableSet (({z : L×N | StrictMono (t z)}∩
    {z : L×N | ∀ j,t z j∈Icc (0:ℝ) 1}) ∩
    {z : L×N | ∀ i : I,(fun w : {u // u∈Cone (addr i)}=>z.2 (key (.inr ⟨i,w⟩)))∈
      freshCandidateConeMass (addr i) (fuel i) (pin z (slot i))})
  apply MeasurableSet.inter
  · apply MeasurableSet.inter
    · unfold StrictMono
      simp only [setOf_forall]
      apply MeasurableSet.iInter
      intro a
      apply MeasurableSet.iInter
      intro b
      apply MeasurableSet.iInter
      intro _
      exact measurableSet_lt (hL a) (hL b)
    · simp only [setOf_forall]
      exact MeasurableSet.iInter (fun j=>measurableSet_Icc.preimage (hL j))
  · simp only [setOf_forall]
    apply MeasurableSet.iInter
    intro i
    exact (measurable_fresh_candidate_cone_mass (addr i) (fuel i) (fun z=>pin z (slot i))
      (hP (slot i))).preimage (measurable_id.prodMk (measurable_pi_lambda _ fun j=>
        (measurable_pi_apply (key (.inr ⟨i,j⟩))).comp measurable_snd))

theorem event_le_restricted_split_measure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (f : X≃ᵐY) (E old : Set X) (paid : Set Y) (hPaid : MeasurableSet paid)
    (hSub : ∀ x∈E,x∈old ∧ f x∈paid) :
    μ E≤Measure.map f (μ.restrict old) paid := by
  have hPre : MeasurableSet (f ⁻¹' paid) := hPaid.preimage f.measurable
  rw [Measure.map_apply f.measurable hPaid,Measure.restrict_apply hPre]
  exact measure_mono (fun x hx=>⟨(hSub x hx).2,(hSub x hx).1⟩)

end
end JSP960.TrueFourCycle

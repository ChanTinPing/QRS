module

public import SATReverseDecisionStake
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {d : ℕ} {Γ : SignedReports d}

abbrev Twin (d : ℕ) := Output d × Output d
abbrev Duo (d : ℕ) := Policy d (Twin d)

def obey (a : Duo d) (i : Fin 3) : InRule d i :=
  fun t q=>let z := unpack d i q; a (t,decodedSign z.1,decodedSign z.2) z

theorem obey_meas {a : Duo d} (ha : ∀ z,Measurable (a z)) (i : Fin 3) (t : Shape d) :
    Measurable (obey a i t) := by
  have hm : Measurable (Function.uncurry a) := measurable_from_prod_countable_right ha
  have hu := (unpack d i).measurable
  exact hm.comp ((measurable_const.prodMk (((decodedSign_meas d).comp (measurable_fst.comp hu)).prodMk
    ((decodedSign_meas d).comp (measurable_snd.comp hu)))).prodMk hu)

def quoteRule (i : Fin 3) (a : InRule d i) : Duo d :=
  fun z=>a z.1 ∘ (unpack d i).symm

theorem quoteRule_meas (i : Fin 3) {a : InRule d i} (ha : ∀ t,Measurable (a t)) (z : Place d) :
    Measurable (quoteRule i a z) :=
  (ha _).comp (unpack d i).symm.measurable

theorem obey_quote (i : Fin 3) (a : InRule d i) : obey (quoteRule i a) i = a := by
  funext t x
  simp [obey,quoteRule]

def twins (K : Letter d → ProbabilityMeasure (Output d)) (i : Fin 3) (r : Triple d) :=
  (K (r (i.succAbove 0)) : Measure (Output d)).prod (K (r (i.succAbove 1)) : Measure (Output d))

instance twins_prob (K : Letter d → ProbabilityMeasure (Output d)) (i : Fin 3) (r : Triple d) :
    IsProbabilityMeasure (twins K i r) := by unfold twins; infer_instance

theorem keep_order (h : CountableFixed d Γ) (i : Fin 3) (r : Triple d) :
    MeasurePreserving (unpack d i) (array h i r) (twins (h.reply false) i r) :=
  unpack_law i (fun k=>h.reply false (r k.val))

theorem ink_preserving (d : ℕ) (i : Fin 3) :
    MeasurePreserving (fun w=>ink d w i) actualClauseSignedWordBase (signedActualEdgeLaw d) :=
  (show MeasurePreserving (signedActualEdgeReport d)
    (rootedClauseWarningLaw.prod (probeMeasure fairBitLaw)) (signedActualEdgeLaw d)
      from ⟨signedActualEdgeReport_measurable _,rfl⟩).comp (actualClauseSinglePort_preserving i)

theorem ink_live (d : ℕ) : ∀ᵐ w ∂actualClauseSignedWordBase,
    ∀ i : Fin 3, Live (ink d w i) := by
  filter_upwards [positive_cell actualClauseSignedWordBase (ink_meas d)] with w hw
  apply lot_live
  rw [lot,_root_.smul_apply,smul_eq_mul,Measure.map_apply (ink_meas d) (measurableSet_singleton _)]
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr Boundary.density_pos).ne' hw

theorem pay_meas {A : Type} [MeasurableSpace A] (n : ℕ) (b : Bool)
    {a : A→UnitInterval} (ha : Measurable a) :
    Measurable (fun q=>gain n (if b then 1 else 0) (a q).val) :=
  (gain_cont n).measurable.comp (measurable_const.prodMk ha.subtypeVal)

theorem observed (h : CountableBayes d Γ) (n : ℕ) (i : Fin 3) {a : Duo d}
    (ha : ∀ z,Measurable (a z)) (r : Triple d) (hr : ∀ k,Live (r k)) :
    pay n (bit (r i)) (array h.fixed i r) (obey a i (reportTag (r i))) =
    pay n (bit (r i)) (twins (h.fixed.reply false) i r) (a (panelTag (face i r))) := by
  let g := fun z : Twin d=>a (reportTag (r i),decodedSign z.1,decodedSign z.2) z
  have hm : Measurable (Function.uncurry a) := measurable_from_prod_countable_right ha
  have hg : Measurable g := hm.comp ((measurable_const.prodMk (((decodedSign_meas d).comp measurable_fst).prodMk
    ((decodedSign_meas d).comp measurable_snd))).prodMk measurable_id)
  have hx := keep_order h.fixed i r
  have hk : pay n (bit (r i)) (array h.fixed i r) (obey a i (reportTag (r i))) =
      pay n (bit (r i)) (twins (h.fixed.reply false) i r) g := by
    unfold pay
    rw [←hx.map_eq,integral_map hx.measurable.aemeasurable (pay_meas n _ hg).aestronglyMeasurable]
    rfl
  rw [hk,pay,pay]
  apply integral_congr_ae
  unfold twins
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (decodedSign_correct h (hr (i.succAbove 0))),
    Measure.quasiMeasurePreserving_snd.ae (decodedSign_correct h (hr (i.succAbove 1)))] with q h₁ h₂
  dsimp only [g]
  rw [h₁,h₂]
  rfl

#print axioms obey_meas
#print axioms observed
end Response.SATModel.ReverseReport.Cavity

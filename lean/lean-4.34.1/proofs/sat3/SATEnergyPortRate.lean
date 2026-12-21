module

public import SATEnergyFrameAccess
public import SATEnergyPriceColumnsBary
public import SATEnergyPortTruth
@[expose] public section

/-! On positive physical words the count/edge coefficients converge
on the very same cofinal family that produced the reports. -/
noncomputable section
open scoped Classical ENNReal Topology BoundedContinuousFunction
open Finset Filter MeasureTheory Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open ReverseReport ReverseReport.PortHead CensusReturn
set_option maxHeartbeats 400000
set_option maxRecDepth 5000

variable {d : ℕ} {e : LiteralEdgeReport d ↪ ℕ}
namespace Size
def sample (x : Size e) := fittedFrame d x.D x.N (keep_meas d e x.m) x.hs

def seen (x : Size e) (s : Bool) (w : CountedReport (SignedLiteralEdgeReport d)) : ℕ :=
  if s then x.sample.clCount (rawRead (encode e x.m) w)
  else x.sample.vrCount (rawRead (encode e x.m) w)

def mass (x : Size e) (j : SignedLiteralEdgeReport d) : ℝ :=
  fibreWeight x.letter x.F.sampler.p.w (some j)

def rate (x : Size e) (s : Bool) (z : PortHead.Name) (w : Live d s z) : ℝ :=
  (x.seen s ⟨z.1.1,w.val⟩ : ℝ) * (x.N : ℝ)⁻¹ / ∏ k : OtherSlots z.2, x.mass (w.val k.val)

private theorem mn {A J : Type} [Fintype A] (p : Probe.Law A) (u : A → Option J) (j : J) : 0 ≤ fibreWeight u p.w (some j) :=
  sum_nonneg fun _ _ => p.nonneg _

theorem mass_nn (x : Size e) (j : SignedLiteralEdgeReport d) : 0 ≤ x.mass j :=
  mn x.F.sampler.p x.letter j

theorem rate_nn (x : Size e) (s : Bool) (z : PortHead.Name) (w : Live d s z) : 0 ≤ x.rate s z w :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
    (prod_nonneg fun _ _ => x.mass_nn _)

end Size

theorem live_sign (s : Bool) (z : PortHead.Name) (w : Live d s z) :
    publicSigns s ⟨z.1.1,w.val⟩ = z.1.2 := by
  by_contra h
  exact w.property (ite_eq_right h)

theorem live_length (z : PortHead.Name) (w : Live d true z) : z.1.1 = 3 := by
  by_contra h
  have he : actualClauseSignedWord d ⁻¹' {⟨z.1.1,w.val⟩} = ∅ := by
    ext a
    exact iff_of_false (fun hm => h (congrArg Sigma.fst (Set.mem_singleton_iff.mp hm)).symm)
      (Set.notMem_empty _)
  let : MeasurableSingletonClass (CountedReport (SignedLiteralEdgeReport d)) := countedReport_singleton
  apply w.property
  rw [wordRate,ite_eq_left (live_sign true z w),nativeLiteralWordSides_apply_clause,
    actualClauseSignedWordLaw,_root_.smul_apply,smul_eq_mul,
    Measure.map_apply (actualClauseSignedWord_measurable d) (measurableSet_singleton _),
    he,measure_empty,mul_zero]

variable {F : Filter (Witness e)} {Γ : SignedReports d}

theorem seen_lim (hk : Tendsto Witness.key F threeCutoff) (s : Bool) (z : PortHead.Name)
    (w : Live d s z) :
    Tendsto (fun x : Witness e => (x.toSize.seen s ⟨z.1.1,w.val⟩ : ℝ) * (x.toSize.N : ℝ)⁻¹)
      F (𝓝 (wordRate d s z.1 w.val).toReal) := by
  rw [wordRate,ite_eq_left (live_sign s z w)]
  simp_rw [← div_eq_mul_inv]
  let m := fun x : Witness e => x.toSize.m
  let D := fun x : Witness e => x.toSize.D
  let N := fun x : Witness e => x.toSize.N
  let ok := fun x : Witness e => x.toSize.hs
  cases s
  · exact vrCount_limit m D N ok hk ⟨z.1.1,w.val⟩ (Fin.pos z.2)
  · exact clCount_limit m D N ok hk ⟨z.1.1,w.val⟩ (live_length z w)

theorem mass_lim (hk : Tendsto Witness.key F threeCutoff)
    (j : SignedLiteralEdgeReport d) :
    Tendsto (fun x : Witness e => x.toSize.mass j)
      F (𝓝 ((signedActualEdgeLaw d).real {j})) := by
  refine ((column_filter e j).comp hk).congr' ?_
  filter_upwards [hk.eventually (cutoff_event (P:=fun m _ => e j.2 < m)
    ((eventually_gt_atTop (e j.2)).mono (fun _ h => Eventually.of_forall fun _ => h)))] with x hx
  exact (x.toSize.prior_eq j hx).symm

theorem rate_lim (hk : Tendsto Witness.key F threeCutoff)
    (hΓ : BayesProof.Prior Γ) (s : Bool) (z : PortHead.Name) (w : Live d s z) :
    Tendsto (fun x : Witness e => x.toSize.rate s z w) F (𝓝 (coef s z w)) := by
  let _ : IsProbabilityMeasure (signedActualEdgeLaw d) :=
    (Measure.isProbabilityMeasure_map_iff (signedActualEdgeReport_measurable d).aemeasurable).2 inferInstance
  refine (seen_lim hk s z w).div (tendsto_finsetProd _ (fun k _ => mass_lim hk (w.val k.val))) ?_
  apply prod_ne_zero_iff.mpr
  intro k _
  have ht := BayesProof.live hΓ s z.1 w.val w.property k.val
  rw [hΓ] at ht
  exact ENNReal.toReal_ne_zero.mpr ⟨ht,measure_ne_top _ _⟩

#print axioms rate_lim
end Response.SATModel.EnergyBridge.WindowTrace

module

public import ERReportTypedPinSplice
public import ERReportStageNamed
@[expose] public section

open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing Response.Observation
open Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A O : Type} [Fintype A] [Fintype O]
    {d : ℝ} {l k j n t H : ℕ} {hd : 0 < d} {stars : Stars l A k}
    {rev : A → A} {a : ℝ}
    (b : Buffer hd stars rev j (n+t) H a) (T : Input l A k j → Prop)


set_option maxHeartbeats 850000 in
/-- The source conditions only on the genuine nominated hole, as in
the original left read. The extra sibling-outward event is used and
paid internally, in the same type-conditioned physical experiment. -/
theorem typed_named_hole_emission_L1
    (R : Finset (Response.ER.Profile.Slots (j*B l)))
    (r : Response.ER.Profile.Slots (j*B l))
    (hr : r ∈ R) (e : Fin t ≃ SiblingSlots R r)
    (E F : (z : Input l A k j) → Pairing rev (b.trial.words z) → Probe.Law O)
    (fallback : Input l A k j → Counts (RequestOrbit rev) → Probe.Law O)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (same : ∀ z P, posteriorL1 (E z P) (F z P) ≤ ζ)
    {p₀ L : ℝ} (hH : 0 < H) (hp : 0 < p₀) (hL : 0 < L)
    (hp₀ : ∀ a, p₀ ≤ (Macro.marginal hd stars).w a)
    (hslot : L+1+a ≤ ((2*(j*B l):ℕ):ℝ)*p₀)
    (hdemand : 2*(t:ℝ)+a ≤ ((2*(n+t):ℕ):ℝ)*p₀)
    (hη : reportSlotTol l j a < p₀)
    (hsmall : reportBufferEps l j H t a p₀ L ≤ 1/2)
    (hT : 0 < prob b.trial.q (keep T))
    (hRare : exposure A l j (n+t) a < prob b.trial.q (keep T)) :
    posteriorL1 (SATGraph.mix (after (after b.trial.original (keep (fun x => T (b.trial.raw x))))
        (keep (stageNamedHole b.trial r)))
      (fun x => E (b.trial.raw x) (b.trial.state x)))
      (reattachedStage (typedBufferStage b T hT hRare) R r hr
        F fallback) ≤
      4*reportBufferEps l j H t a p₀ L +
        2*(exposure A l j (n+t) a / prob b.trial.q (keep T)) + (t:ℝ)/Real.sqrt (((n:ℝ)+1)*p₀) +
        ζ + 2 * (((reportRemainderTol H a+reportSlotTol l j a)/(p₀-reportSlotTol l j a)+
          reportBufferEps l j H t a p₀ L)/(1-(reportRemainderTol H a+reportSlotTol l j a)/(p₀-reportSlotTol l j a))) := by
  let S := typedBufferStage b T hT hRare
  let P := S.original
  let emit := fun x : S.Hidden => E (S.raw x) (S.state x)
  let δ := (reportRemainderTol H a+reportSlotTol l j a)/(p₀-reportSlotTol l j a)
  let ε := reportBufferEps l j H t a p₀ L
  let c := ((2*H:ℕ):ℝ)/(Fintype.card (Response.ER.Profile.Slots (j*B l)):ℝ)
  obtain ⟨_, _, hc, _, hrel⟩ :=
    buffer_splice_parameters b R r hr e hH hL hp₀ hslot hdemand hη
  have nonδ : 0 ≤ δ := by
    have a₀ := b.radius
    have den := sub_pos.mpr hη
    unfold δ
    apply div_nonneg _ den.le
    unfold reportRemainderTol reportSlotTol
    positivity
  have less : δ ≤ ε := by
    change δ ≤ δ+(1+δ)*((t:ℝ)*(((2*H+t:ℕ):ℝ)/L))
    exact le_add_of_nonneg_right (by positivity)
  have δsmall : δ < 1 := by
    have h := less.trans hsmall
    linarith
  have εsmall : ε < 1 := by dsimp [ε]; linarith
  have hi : |prob P (keep (stageNamedHole S r))-c| ≤ c*δ :=
    stage_named_rate_of_stock S r (Macro.marginal hd stars).w (show 0 < 2*H by omega)
      hp₀ hη (buffer_stock_norm b hH) (buffer_slot_norm b)
  have hrate : |prob P (keep (stageRootEvent S R r))-c| ≤ c*ε := by
    rw [show P = S.original from rfl,actual_stage_root_mass]
    have hb := abs_avg_sub (select _ _ S.positive) (stageRootRate S R r) (fun _ => c)
    rw [avg_const] at hb
    refine hb.trans ((Probe.mono _ (g := fun _ => c*ε) ?_).trans_eq (avg_const _ _))
    intro z
    exact hrel z
  let O := fun x : S.Hidden => ∀ j ∈ R, j ≠ r → ∃ u ∉ R, (S.state x).adj j u
  have extra := local_extra_visible_loss P (stageNamedHole S r) O emit hc δsmall εsmall hi hrate
  let left := SATGraph.mix (after P (keep (stageNamedHole S r))) emit
  let bridge := SATGraph.mix (after P (keep (stageRootEvent S R r))) emit
  let target := reattachedStage S R r hr F fallback
  have pEq : P = after b.trial.original (keep (fun x => T (b.trial.raw x))) :=
    fixedVisibleStage_original b.trial T hT _
  rw [← pEq]
  have first : posteriorL1 left bridge ≤ 2*((δ+ε)/(1-δ)) := by
    rw [show posteriorL1 left bridge = posteriorL1 bridge left from
      sum_congr rfl (fun x _ => abs_sub_comm (left.w x) (bridge.w x))]
    exact extra
  have second := typed_buffer_emission_pair_L1 b T R r hr e E F fallback hζ same hH hp hL hp₀
    hslot hdemand hη hsmall hT hRare
  rw [← pEq] at second
  have triangle := (lawL1_triangle left bridge target).trans (add_le_add first second)
  exact triangle.trans_eq (by ring)

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.typed_named_hole_emission_L1

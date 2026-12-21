module

public import TrueFourCycleDirectNativeMixedBudget
public import TrueFourCycleDirectLiteralCells
public import TrueFourCycleIndependentClipRecovery
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem direct_enabled_residual_nonneg (F : Finset Offer) (A : Offer)
    (g : Graph) (e : Edge) (t : ℝ) :
    0≤directEnabledResidual F A g e t := by
  classical
  unfold directEnabledResidual
  split
  · apply setIntegral_nonneg measurableSet_Ioc
    intro r _
    unfold rawGateMixedMean
    apply integral_nonneg
    intro x
    unfold offMixedSurvival pind
    dsimp only
    split <;> norm_num
  · exact le_rfl

/-- Native probabilities: after removing both incident gates, the
reference dominates the original survival, and the absolute change
to any prescribed all-off reference pays only the two quantities
already priced at the actual accepted cutoff. -/
theorem direct_raw_versus_reference (F Q : Finset Offer) (A B : Offer) (hne : A≠B)
    (g : Graph) (hg : g.Nodup) (e : Edge) (heA : e∈A.edges) (heB : e∈B.edges)
    {t : ℝ} (ht : t≤1) :
    let K := (F.erase A).erase B
    let m := rawResourceMarginal F g e t
    let u := rawResourceMarginal K g e t
    let z := rawResourceMarginal Q g e t
    m≤u ∧ |m-z|≤
      (directEnabledResidual (F.erase B) A g e t+directEnabledResidual (F.erase A) B g e t)+|u-z| := by
  classical
  intro K m u z
  have ha := raw_direct_enabled_residual F A g hg e heA ht
  have hb := raw_direct_enabled_residual (F.erase A) B g hg e heB ht
  have hmu : m≤u := by
    dsimp [m,u,K]
    linarith [direct_enabled_residual_nonneg F A g e t,
      direct_enabled_residual_nonneg (F.erase A) B g e t]
  have hTwo := direct_two_enabled_budget F A B hne g hg e heA heB ht
  change u-m≤_ at hTwo
  refine ⟨hmu,?_⟩
  have h : |m-u| ≤ directEnabledResidual (F.erase B) A g e t +
      directEnabledResidual (F.erase A) B g e t := by
    rw [abs_of_nonpos (sub_nonpos.mpr hmu)]
    linarith only [hTwo]
  rw [show m-z=m-u+(u-z) by ring]
  exact (abs_add_le _ _).trans (add_le_add h le_rfl)

/-- Final native per-rim algebra specialized to all-on vs all-off.
Only the clean direct price gets the other-live-rim envelope. The
all-off intrinsic clip term is charged solely on live-face histories. -/
theorem direct_four_rim_native_charge
    (m noInc z U direct nonincident intrinsic : Fin 4→ℝ)
    (live : Fin 4→Bool) (hasFace : Prop) [Decidable hasFace] (p b : ℝ)
    (hp : 0≤p) (hp₁ : p≤1)
    (hM : ∀ i,0≤m i ∧ m i≤1) (hZ : ∀ i,0≤z i ∧ z i≤1)
    (hU : ∀ i,0≤U i) (hB : ∀ i,max p (U i)≤b)
    (hEmpty : ∀ i,live i=false→m i=0 ∧ z i=0)
    (hFace : ¬hasFace→m=z)
    (hRaw : ∀ i,m i≤noInc i ∧ |m i-z i|≤direct i+nonincident i)
    (hNI : ∀ i,|noInc i-z i|≤nonincident i)
    (hIntrinsic : ∀ i,max 0 (z i-U i) ≤ intrinsic i)
    (hPay : ∀ i,0≤nonincident i) :
    |(∏ i,(m i-p))-(∏ i,(z i-p))|≤
      p^(4-liveRimCount live)*b^(liveRimCount live-1)*
        (∑ i,if live i then direct i+nonincident i else 0)+
      (if hasFace then p^(Finset.univ.filter fun i=>live i=false).card*
         (∑ i,if live i then 2*intrinsic i+nonincident i else 0) else 0) := by
  have hpM i : |min (m i) (U i)-p|≤b :=
    (clipped_centered_envelope _ _ _ (hM i).1 hp (hU i)).trans (hB i)
  have hpZ i : |min (z i) (U i)-p|≤b :=
    (clipped_centered_envelope _ _ _ (hZ i).1 hp (hU i)).trans (hB i)
  refine direct_raw_product_from_clipped_and_defect m z U (fun i=>direct i+nonincident i)
    live p b _ hp hU hEmpty (fun i _=>hpM i) (fun i _=>hpZ i) (fun i _=>(hRaw i).2) ?_
  have h := clip_difference_only_when_chord_live m z noInc z z U intrinsic nonincident (fun _=>0)
    U live hasFace p hp hp₁ hM hZ hU hEmpty hFace (fun i=>⟨(hRaw i).1,le_rfl⟩)
    (fun i=>⟨by linarith [(le_abs_self (noInc i-z i)).trans (hNI i)],by simp⟩)
    (fun i=>⟨by linarith [(le_max_right 0 (z i-U i)).trans (hIntrinsic i)],le_rfl⟩)
    (fun i=>⟨(le_max_left _ _).trans (hIntrinsic i),hPay i,le_rfl⟩)
  simpa using h

end
end JSP960.TrueFourCycle

module

public import BookPrivateCavitySameMStaticTrueDegreeGateCanonicalPredictorBridge
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset Filter MeasureTheory JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.PreparedCalibration
open scoped Classical Topology BigOperators ENNReal
noncomputable section

theorem degree_gate_cover_limit_is_paired_root (u v : ℕ) (base : Offer)
    (g : Graph) (T : Finset Offer) (hw : ∀ q∈T,Eligible g q) (hr : canonicalEdge u v∈g)
    (τ : CutFace T) :
    let C := physicalCatalog g T hw
    let e : CutEdge g := ⟨canonicalEdge u v,List.mem_toFinset.mpr hr⟩
    ∀ (M : C(ClockWindow,(CutEdge g×CutFace T)→ℝ)),
      Tendsto C.depthMap atTop (𝓝 M) →
      degreeGateCoverLimit clockMeasure u v base T=C.survive (extendMap M) e 1 := by
  intro C e M hM
  have hOne : (1:ℝ)∈Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hG := degree_gate_cover_limit_spec clockMeasure u v base T
  have hT := tape_survival_tendsto_cavity C M hM e none 1 hOne
  change Tendsto (fun n=>(C.privateTapeLaw n e none) {x | C.tapeSurvives n e none 1 x}) atTop
    (𝓝 (ENNReal.ofReal (C.survive (extendMap M) e 1))) at hT
  have hC := (ENNReal.continuousAt_toReal (ENNReal.ofReal_ne_top : ENNReal.ofReal (C.survive (extendMap M) e 1)≠⊤)).tendsto.comp hT
  have hC' : Tendsto (fun n=>degreeGateFiniteRoot (degreeGateCoverStart u v base) T (0,1) (fun _=>true) n)
      atTop (𝓝 ((ENNReal.ofReal (C.survive (extendMap M) e 1)).toReal)) :=
    hC.congr (fun n=>(degree_gate_plain_finite_is_native_private u v base g T hw hr τ n).symm)
  have hPos : 0≤C.survive (extendMap M) e 1 :=
    prod_nonneg fun q _=>sub_nonneg.mpr (limitHit_bounds C M hM ⟨1,hOne⟩ e q).2
  rw [ENNReal.toReal_ofReal hPos] at hC'
  exact tendsto_nhds_unique hG hC'

/-- Canonical finite rank assay and the actual signed-predictor observable
have the same independent cavity limit, at the explicit factorial error. -/
theorem degree_gate_canonical_callMass_approximates_rootPay
    {Root : Type*} [Fintype Root] [DecidableEq Root] {g : Graph} {os : List Offer} {L : ℕ}
    (A : Finset Offer) (hos : os.toFinset=liveProposals A g)
    (u v : ℕ) (base : Offer) (hr : canonicalEdge u v∈g)
    (τ : CutFace os.toFinset) (tag : Root) (n : ℕ) (hn : n=0 ∨ n-1≤L)
    (B : ℝ) (hB : 0≤B) :
    let hw : ∀ q∈os.toFinset,Eligible g q := fun _ hq=>Finset.mem_filter.mp (hos ▸ hq) |>.2
    let C := physicalCatalog g os.toFinset hw
    let e : CutEdge g := ⟨canonicalEdge u v,List.mem_toFinset.mpr hr⟩
    (∀ i,((C.offers i).card:ℝ)≤B)→
    |(callMass (rootCall (g:=g) (os:=os) (L:=L) tag {e}) n 1).toReal-
      degreeGatePhysicalRootPay clockMeasure u v base A g|≤
      ((C.offers e).card:ℝ)*((2*B)^n/(Nat.factorial (n+1):ℝ)) := by
  intro hw C e hRows
  obtain ⟨M,hM,hV,_,_⟩ := exists_continuous_pairedOnUnit C hB hRows
  have hR := degree_gate_cover_limit_is_paired_root u v base g os.toFinset hw hr τ M hM
  have hP : degreeGatePhysicalRootPay clockMeasure u v base A g=C.survive (extendMap M) e 1 := by
    rw [degreeGatePhysicalRootPay,ite_eq_left hr,←hos]
    exact hR
  rw [hP,degree_gate_canonical_callMass_eq_plain_finite u v base hw hr τ tag n hn,
    degree_gate_plain_finite_is_native_private u v base g os.toFinset hw hr τ n,abs_sub_comm]
  have hT := private_tape_truncation_error C M hM hV hB hRows n e (show (1:ℝ)∈Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  simpa only [one_pow,mul_one] using hT

end
end JSP960.BookPrivateCavity

module

public import TrueFourCycleReplicaCutoff
public import TrueFourCycleMarkedBraceSupport
@[expose] public section

/-! Genuine first marked brace witnesses at one common raw cutoff. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline MeasureTheory Filter Set
noncomputable section

private theorem noRaw_hybrid_of_replica {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (l : ℕ) (x : RawTwoTape d) (h : ¬ replicaLongWalk label l x) (k : ℕ) :
    ¬ rawOfferWalkWithin S (queryClock label (hybrid x k)) l := by
  intro hw
  apply h
  let slot (i : Fin d) := if i.val < k then false else true
  apply rawOfferWalk_le_replicaLongWalk label x slot l
  convert hw using 2
  funext i
  by_cases hi : i.val < k <;> simp [slot,hybrid,hi]

private theorem noRaw_hybridSwap_of_replica {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (l : ℕ) (x : RawTwoTape d) (h : ¬ replicaLongWalk label l x) (k : ℕ) (j : Fin d) :
    ¬ rawOfferWalkWithin S (queryClock label (hybrid (pointSwap j x) k)) l := by
  intro hw
  apply h
  let slot (i : Fin d) := (pointSwapIndex j (i,if i.val < k then false else true)).2
  apply rawOfferWalk_le_replicaLongWalk label x slot l
  convert hw using 2
  funext i
  have hfst (b : Bool) : (pointSwapIndex j (i,b)).1 = i := by
    by_cases hi : i = j
    · subst i
      cases b <;> simp [pointSwapIndex]
    · rw [pointSwapIndex,Equiv.swap_apply_of_ne_of_ne]
      · intro he; exact hi (congrArg Prod.fst he)
      · intro he; exact hi (congrArg Prod.fst he)
  unfold hybrid slot
  split <;> simp only [pointSwap_apply] <;> congr 1 <;> exact Prod.ext (hfst _).symm rfl

/-- The left discrete derivative in the polarization has an entered
path to the actual pivot. Every other candidate type keeps its mark. -/
theorem leftPhysDiff_has_path_at {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (g : Graph) (hg : g.Nodup) (hinit : ∀ T ∈ S.toList, Eligible g T)
    {F : Finset Edge} (hF : F ⊆ g.toFinset) (e : SeedTag F) (i : Fin d) (capacity cutoff : ℕ)
    (t : ℝ) (ht : t ≤ 1) (x : RawTwoTape d) (times : List ℝ)
    (hCap : ¬ replicaLongWalk label cutoff x)
    (hGood : GoodPhysicalTwoTape x times) (hMem : t ∈ times)
    (h : leftDiff i (physicalRootFunction label g e.val t) x ≠ 0) :
    rootHasPhysicalPairedPivotAt label g hinit hF e i capacity cutoff t
      (hybrid x d) (hybrid (pointSwap i x) d) := by
  apply actualRoot_difference_has_physicalPivotAt label g hg hinit hF e i capacity cutoff t ht
  · exact hybrid_inj hGood.1 d
  · exact hybrid_inj (pointSwap_inj hGood.1 i) d
  · intro j
    exact hGood.2.1 _
  · intro j
    unfold hybrid
    rw [pointSwap_apply]
    exact hGood.2.1 _
  · intro j
    exact hGood.2.2 t hMem _
  · intro j
    unfold hybrid
    rw [pointSwap_apply]
    exact hGood.2.2 t hMem _
  · exact hybrid_pointSwap_agree x i d
  · exact noRaw_hybrid_of_replica label cutoff x hCap _
  · exact noRaw_hybridSwap_of_replica label cutoff x hCap _ _
  · exact sub_ne_zero.mp h

/-- The right derivative uses consecutive hybrids; its ordinary
coordinates agree identically, including all untouched raw marks. -/
theorem rightPhysDiff_has_path_at {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (g : Graph) (hg : g.Nodup) (hinit : ∀ T ∈ S.toList, Eligible g T)
    {F : Finset Edge} (hF : F ⊆ g.toFinset) (e : SeedTag F) (i : Fin d) (capacity cutoff : ℕ)
    (t : ℝ) (ht : t ≤ 1) (x : RawTwoTape d) (times : List ℝ)
    (hCap : ¬ replicaLongWalk label cutoff x)
    (hGood : GoodPhysicalTwoTape x times) (hMem : t ∈ times)
    (h : pivotDiff i (physicalRootFunction label g e.val t) x ≠ 0) :
    rootHasPhysicalPairedPivotAt label g hinit hF e i capacity cutoff t
      (hybrid x (i.val+1)) (hybrid x i.val) := by
  apply actualRoot_difference_has_physicalPivotAt label g hg hinit hF e i capacity cutoff t ht
  · exact hybrid_inj hGood.1 _
  · exact hybrid_inj hGood.1 _
  · intro j
    exact hGood.2.1 _
  · intro j
    exact hGood.2.1 _
  · intro j
    exact hGood.2.2 t hMem _
  · intro j
    exact hGood.2.2 t hMem _
  · exact hybrid_succ_agree x i
  · exact noRaw_hybrid_of_replica label cutoff x hCap _
  · exact noRaw_hybrid_of_replica label cutoff x hCap _
  · exact sub_ne_zero.mp h

/-- Each actual first-brace contribution is supported, almost surely,
on two entered ancestry paths to the same raw type; the second active
root is determined by the product rule, not by the passive label. -/
theorem ae_activePassiveBrace_has_two_paths_at {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (g : Graph) (hg : g.Nodup) (hinit : ∀ T ∈ S.toList, Eligible g T)
    {F : Finset Edge} (hF : F ⊆ g.toFinset) (a b c : SeedTag F) (i : Fin d) (capacity cutoff : ℕ)
    (t₁ t₂ t₃ : ℝ) (h₁ : t₁ ≤ 1) (h₂ : t₂ ≤ 1) (h₃ : t₃ ≤ 1) :
    ∀ᵐ x : RawTwoTape d ∂(PriorityClockLaw.clockMeasure BookPrivateCavity.clockMeasure),
      ¬ replicaLongWalk label cutoff x →
      activePassiveBrace i (physicalRootFunction label g a.val t₁)
          (physicalRootFunction label g b.val t₂) (physicalRootFunction label g c.val t₃) x ≠ 0 →
      rootHasPhysicalPairedPivotAt label g hinit hF a i capacity cutoff t₁
        (hybrid x d) (hybrid (pointSwap i x) d) ∧
        (rootHasPhysicalPairedPivotAt label g hinit hF b i capacity cutoff t₂ (hybrid x (i.val+1)) (hybrid x i.val) ∨
          rootHasPhysicalPairedPivotAt label g hinit hF c i capacity cutoff t₃
            (hybrid x (i.val+1)) (hybrid x i.val)) := by
  filter_upwards [ae_goodPhysicalTwoTape d [t₁,t₂,t₃]] with x hGood hCap h
  unfold activePassiveBrace at h
  obtain ⟨ha,hRest⟩ := mul_ne_zero_iff.mp h
  refine ⟨leftPhysDiff_has_path_at label g hg hinit hF a i capacity cutoff t₁ h₁ x [t₁,t₂,t₃] hCap hGood (by simp) ha,?_⟩
  by_cases hb : pivotDiff i (physicalRootFunction label g b.val t₂) x = 0
  · have hc : pivotDiff i (physicalRootFunction label g c.val t₃) x ≠ 0 := by
      intro he
      exact hRest (by rw [hb,he,zero_mul,mul_zero,zero_add])
    exact Or.inr (rightPhysDiff_has_path_at label g hg hinit hF c i capacity cutoff t₃ h₃ x [t₁,t₂,t₃]
      hCap hGood (by simp) hc)
  · exact Or.inl (rightPhysDiff_has_path_at label g hg hinit hF b i capacity cutoff t₂ h₂ x [t₁,t₂,t₃]
      hCap hGood (by simp) hb)


end
end JSP960.TrueFourCycle

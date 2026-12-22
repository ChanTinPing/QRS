module

public import TrueFourCycleSignedRealPivot
public import BookPrivateCavityUnitSupport
@[expose] public section

/-! Physical support of the two active factors in a three-root
raw-coordinate term. The common type is selected by the original
tape index; the two paths may be logically different. The passive
factor never creates a third mandatory pivotal path. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline MeasureTheory Filter Set
noncomputable section

theorem hybrid_inj {d : ℕ} {x : RawTwoTape d} (hx : Function.Injective x) (k : ℕ) :
    Function.Injective (hybrid x k) := by
  intro u v huv
  exact congrArg Prod.fst (hx huv)

theorem pointSwap_inj {d : ℕ} {x : RawTwoTape d} (hx : Function.Injective x) (i : Fin d) :
    Function.Injective (pointSwap i x) := by
  intro u v h
  rw [pointSwap_apply,pointSwap_apply] at h
  exact (pointSwapIndex i).injective (hx h)

theorem hybrid_succ_agree {d : ℕ} (x : RawTwoTape d) (i : Fin d) :
    ∀ j, j ≠ i → hybrid x (i.val+1) j = hybrid x i.val j := by
  intro j h
  have hlt : (j.val < i.val+1) ↔ (j.val < i.val) := by
    have hn : j.val ≠ i.val := fun h' => h (Fin.ext h')
    omega
  simp only [hybrid,hlt]

theorem hybrid_pointSwap_agree {d : ℕ} (x : RawTwoTape d) (i : Fin d) (k : ℕ) :
    ∀ j, j ≠ i → hybrid x k j = hybrid (pointSwap i x) k j := by
  intro j h
  unfold hybrid
  rw [pointSwap_apply,pointSwapIndex,Equiv.swap_apply_of_ne_of_ne]
  · intro h'
    exact h (congrArg Prod.fst h')
  · intro h'
    exact h (congrArg Prod.fst h')

def GoodPhysicalTwoTape {d : ℕ} (x : RawTwoTape d) (times : List ℝ) : Prop :=
  Function.Injective x ∧ (∀ i, x i ≤ 1) ∧ ∀ t ∈ times, ∀ i, x i ≠ t

theorem ae_goodPhysicalTwoTape (d : ℕ) (times : List ℝ) :
    ∀ᵐ x : RawTwoTape d ∂(PriorityClockLaw.clockMeasure BookPrivateCavity.clockMeasure),
      GoodPhysicalTwoTape x times := by
  let : NullSingletonClass BookPrivateCavity.clockMeasure := by
    unfold BookPrivateCavity.clockMeasure
    infer_instance
  let M : Measure (RawTwoTape d) := PriorityClockLaw.clockMeasure BookPrivateCavity.clockMeasure
  have ht : ∀ᵐ x ∂M, ∀ t ∈ times, ∀ i, x i ≠ t := by
    induction times with
    | nil => exact Eventually.of_forall (by simp)
    | cons t times ih =>
      have h : ∀ᵐ x ∂M, ∀ i, x i ≠ t :=
        Filter.eventually_all.mpr fun i => Measure.ae_eval_ne (fun _ : Fin d × Bool =>
          BookPrivateCavity.clockMeasure) i t
      filter_upwards [h,ih] with x hx hy s hs
      rcases List.mem_cons.mp hs with h | h
      · subst s
        exact hx
      · exact hy s h
  filter_upwards [
    PriorityClockLaw.ae_injective (I:=Fin d × Bool) BookPrivateCavity.clockMeasure,
    BookPrivateCavity.iid_clock_coordinates_unit (I:=Fin d × Bool),ht] with x hI hU hT
  exact ⟨hI,fun i => (hU i).2,hT⟩

/-- The left discrete derivative in the polarization has an entered
path to the actual pivot. Every other candidate type keeps its mark. -/
theorem leftPhysDiff_has_path {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (g : Graph) (hg : g.Nodup) (hinit : ∀ T ∈ S.toList, Eligible g T)
    {F : Finset Edge} (hF : F ⊆ g.toFinset) (e : SeedTag F) (i : Fin d)
    (t : ℝ) (ht : t ≤ 1) (x : RawTwoTape d) (times : List ℝ)
    (hGood : GoodPhysicalTwoTape x times) (hMem : t ∈ times)
    (h : leftDiff i (physicalRootFunction label g e.val t) x ≠ 0) :
    rootHasPhysicalPairedPivot label g hinit hF e i t
      (hybrid x d) (hybrid (pointSwap i x) d) := by
  apply actualRoot_difference_has_physicalPivot label g hg hinit hF e i t ht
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
  · exact sub_ne_zero.mp h

/-- The right derivative uses consecutive hybrids; its ordinary
coordinates agree identically, including all untouched raw marks. -/
theorem rightPhysDiff_has_path {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (g : Graph) (hg : g.Nodup) (hinit : ∀ T ∈ S.toList, Eligible g T)
    {F : Finset Edge} (hF : F ⊆ g.toFinset) (e : SeedTag F) (i : Fin d)
    (t : ℝ) (ht : t ≤ 1) (x : RawTwoTape d) (times : List ℝ)
    (hGood : GoodPhysicalTwoTape x times) (hMem : t ∈ times)
    (h : pivotDiff i (physicalRootFunction label g e.val t) x ≠ 0) :
    rootHasPhysicalPairedPivot label g hinit hF e i t
      (hybrid x (i.val+1)) (hybrid x i.val) := by
  apply actualRoot_difference_has_physicalPivot label g hg hinit hF e i t ht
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
  · exact sub_ne_zero.mp h

/-- Each actual first-brace contribution is supported, almost surely,
on two entered ancestry paths to the same raw type; the second active
root is determined by the product rule, not by the passive label. -/
theorem ae_activePassiveBrace_has_two_paths {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (g : Graph) (hg : g.Nodup) (hinit : ∀ T ∈ S.toList, Eligible g T)
    {F : Finset Edge} (hF : F ⊆ g.toFinset) (a b c : SeedTag F) (i : Fin d)
    (t₁ t₂ t₃ : ℝ) (h₁ : t₁ ≤ 1) (h₂ : t₂ ≤ 1) (h₃ : t₃ ≤ 1) :
    ∀ᵐ x : RawTwoTape d ∂(PriorityClockLaw.clockMeasure BookPrivateCavity.clockMeasure),
      activePassiveBrace i (physicalRootFunction label g a.val t₁)
          (physicalRootFunction label g b.val t₂) (physicalRootFunction label g c.val t₃) x ≠ 0 →
      rootHasPhysicalPairedPivot label g hinit hF a i t₁
        (hybrid x d) (hybrid (pointSwap i x) d) ∧
        (rootHasPhysicalPairedPivot label g hinit hF b i t₂ (hybrid x (i.val+1)) (hybrid x i.val) ∨
          rootHasPhysicalPairedPivot label g hinit hF c i t₃
            (hybrid x (i.val+1)) (hybrid x i.val)) := by
  filter_upwards [ae_goodPhysicalTwoTape d [t₁,t₂,t₃]] with x hGood h
  unfold activePassiveBrace at h
  obtain ⟨ha,hRest⟩ := mul_ne_zero_iff.mp h
  refine ⟨leftPhysDiff_has_path label g hg hinit hF a i t₁ h₁ x [t₁,t₂,t₃] hGood (by simp) ha,?_⟩
  by_cases hb : pivotDiff i (physicalRootFunction label g b.val t₂) x = 0
  · have hc : pivotDiff i (physicalRootFunction label g c.val t₃) x ≠ 0 := by
      intro he
      exact hRest (by rw [hb,he,zero_mul,mul_zero,zero_add])
    exact Or.inr (rightPhysDiff_has_path label g hg hinit hF c i t₃ h₃ x [t₁,t₂,t₃]
      hGood (by simp) hc)
  · exact Or.inl (rightPhysDiff_has_path label g hg hinit hF b i t₂ h₂ x [t₁,t₂,t₃]
      hGood (by simp) hb)

/-- In the independent third-array term the passive root is on the
first factor of the product measure, while the two pivotal paths both
live in the same second, raw two-tape coordinate. -/
theorem ae_independentPassiveBrace_has_two_paths {d : ℕ} {S : Finset Offer}
    (label : Fin d ≃ S) (g : Graph) (hg : g.Nodup) (hinit : ∀ T ∈ S.toList, Eligible g T)
    {F : Finset Edge} (hF : F ⊆ g.toFinset) (a b c : SeedTag F) (i : Fin d)
    (t₁ t₂ t₃ : ℝ) (h₂ : t₂ ≤ 1) (h₃ : t₃ ≤ 1) :
    let U := BookPrivateCavity.clockMeasure
    ∀ᵐ z : (Fin d → ℝ) × RawTwoTape d ∂
        ((PriorityClockLaw.clockMeasure U : Measure (Fin d → ℝ)).prod
          (PriorityClockLaw.clockMeasure U)),
      independentPassiveBrace i (physicalRootFunction label g a.val t₁)
          (physicalRootFunction label g b.val t₂) (physicalRootFunction label g c.val t₃) z ≠ 0 →
        rootHasPhysicalPairedPivot label g hinit hF b i t₂
          (hybrid z.2 d) (hybrid (pointSwap i z.2) d) ∧
        rootHasPhysicalPairedPivot label g hinit hF c i t₃
          (hybrid z.2 (i.val+1)) (hybrid z.2 i.val) := by
  dsimp only
  let μ : Measure (Fin d → ℝ) := PriorityClockLaw.clockMeasure BookPrivateCavity.clockMeasure
  let ν : Measure (RawTwoTape d) := PriorityClockLaw.clockMeasure BookPrivateCavity.clockMeasure
  let : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  have hS : (μ.prod ν).map Prod.snd = ν := Measure.snd_prod
  have hAE : ∀ᵐ z ∂(μ.prod ν), GoodPhysicalTwoTape z.2 [t₂,t₃] := by
    apply ae_of_ae_map (μ:=μ.prod ν) (p:=fun x => GoodPhysicalTwoTape x [t₂,t₃])
      (measurable_snd.aemeasurable)
    rw [hS]
    exact ae_goodPhysicalTwoTape d [t₂,t₃]
  filter_upwards [hAE] with z hGood h
  unfold independentPassiveBrace at h
  obtain ⟨hb,hc⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2
  exact ⟨leftPhysDiff_has_path label g hg hinit hF b i t₂ h₂ z.2 [t₂,t₃] hGood (by simp) hb,
    rightPhysDiff_has_path label g hg hinit hF c i t₃ h₃ z.2 [t₂,t₃] hGood (by simp) hc⟩

end
end JSP960.TrueFourCycle

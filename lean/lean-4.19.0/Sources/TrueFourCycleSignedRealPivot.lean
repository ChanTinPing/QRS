module

public import TrueFourCyclePhysicalPivot
public import TrueFourCycleCovarianceTelescope
public import BookJointSurvivalSeedRun
@[expose] public section

/-! A term of the genuine signed covariance telescope, on two actual
resource-survival queries, carries two physical entered paths to the
same raw triangle type.  These are certificates, not a product
probability bound for their shared outside history. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.ChronologicalScan
open Set
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance : DecidableEq Offer := Classical.decEq _
local instance : BEq Edge := instBEqOfDecidableEq

private theorem before_cutoff_prefix (R : List Offer) (c : Offer → ℝ)
    (hR : R.Nodup) (hc : InjOn c {u | u ∈ R})
    {t : ℝ} (ht : t ≤ 1) (hNo : ∀ u ∈ R, c u ≠ t) :
    prior c t (openedOrder R c 1) = openedOrder R c t := by
  rw [openedOrder_prefix hR c hc ht]
  unfold ChronologicalScan.prior
  rw [List.filter_append]
  have hA : ∀ u ∈ openedOrder R c t, decide (c u < t) = true := by
    intro u hu
    have h := (mem_openedOrder R c t u).mp hu
    exact decide_eq_true (lt_of_le_of_ne h.2 (hNo u h.1))
  have hB : ∀ u ∈ (openedOrder R c 1).filter (fun u => decide (t < c u)),
      ¬ decide (c u < t) = true := by
    intro u hu h
    exact lt_asymm (of_decide_eq_true (List.mem_filter.mp hu).2) (of_decide_eq_true h)
  rw [List.filter_eq_self.mpr hA,List.filter_eq_nil_iff.mpr hB,List.append_nil]

def queryClock {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (x : Fin d → ℝ) : Offer → ℝ :=
  rosterClock S (fun u => x (label.symm u))

def actualQueryOrder {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (x : Fin d → ℝ) : List Offer :=
  openedOrder S.toList (queryClock label x) 1

theorem queryClock_inj {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (x : Fin d → ℝ) (hx : Function.Injective x) :
    InjOn (queryClock label x) {u | u ∈ S.toList} := by
  intro u hu v hv h
  have hu' := Finset.mem_toList.mp hu
  have hv' := Finset.mem_toList.mp hv
  exact congrArg (fun a : S => a.val) (label.symm.injective
    (hx (by simpa only [queryClock,rosterClock,dif_pos hu',dif_pos hv'] using h)))

theorem actualQueryOrder_perm {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (x : Fin d → ℝ) (h : ∀ j, x j ≤ 1) :
    (actualQueryOrder label x).Perm S.toList := by
  apply (List.perm_ext_iff_of_nodup (openedOrder_nodup (Finset.nodup_toList S) _ _)
    (Finset.nodup_toList S)).mpr
  intro u
  change u ∈ openedOrder S.toList (queryClock label x) 1 ↔ u ∈ S.toList
  rw [mem_openedOrder]
  constructor
  · exact And.left
  · intro hu
    have hu' := Finset.mem_toList.mp hu
    refine ⟨hu,?_⟩
    simpa only [queryClock,rosterClock,dif_pos hu'] using h (label.symm ⟨u,hu'⟩)

theorem queryClock_only_changed_type {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (i : Fin d) (x y : Fin d → ℝ) (h : ∀ j, j ≠ i → x j = y j) :
    ∀ U, U ≠ (label i).val → queryClock label x U = queryClock label y U := by
  intro U hu
  by_cases hm : U ∈ S
  · have hx : label.symm ⟨U,hm⟩ ≠ i := by
      intro hh
      apply hu
      exact congrArg (fun a : S => a.val) (label.symm_apply_eq.mp hh)
    simpa only [queryClock,rosterClock,dif_pos hm] using h (label.symm ⟨U,hm⟩) hx
  · simp [queryClock,rosterClock,hm]

/-- The witness for a specific real root, with its physical type
labels owned by the same seed roster as in the marked support ledger. -/
def rootHasPhysicalPairedPivot {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (g : Graph) (hinit : ∀ T ∈ S.toList, Eligible g T) {F : Finset Edge}
    (hF : F ⊆ g.toFinset) (e : SeedTag F) (i : Fin d)
    (t : ℝ) (x y : Fin d → ℝ) : Prop :=
  let P := actualPresentation (SeedTag F) g S.toList (S.card+1) hinit
  let c := rootCall e {seedEmbed hF e}
  (∃ path, PairedPivotPath (P.catalog ∘ P.next) P.kind (label i).val
      (S.card+1) (queryClock label x ∘ P.kind) (queryClock label y ∘ P.kind)
      t (P.catalog c) path) ∨
  (∃ path, PairedPivotPath (P.catalog ∘ P.next) P.kind (label i).val
      (S.card+1) (queryClock label y ∘ P.kind) (queryClock label x ∘ P.kind)
      t (P.catalog c) path)

theorem actualRoot_difference_has_physicalPivot {d : ℕ} {S : Finset Offer}
    (label : Fin d ≃ S) (g : Graph) (hg : g.Nodup)
    (hinit : ∀ T ∈ S.toList, Eligible g T) {F : Finset Edge}
    (hF : F ⊆ g.toFinset) (e : SeedTag F) (i : Fin d)
    (t : ℝ) (ht : t ≤ 1) (x y : Fin d → ℝ)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hx1 : ∀ j, x j ≤ 1) (hy1 : ∀ j, y j ≤ 1)
    (hxt : ∀ j, x j ≠ t) (hyt : ∀ j, y j ≠ t)
    (hAgree : ∀ j, j ≠ i → x j = y j)
    (hDiff : physicalRootFunction label g e.val t x ≠ physicalRootFunction label g e.val t y) :
    rootHasPhysicalPairedPivot label g hinit hF e i t x y := by
  let P := actualPresentation (SeedTag F) g S.toList (S.card+1) hinit
  let c : Call (SeedTag F) g S.toList (S.card+1) := rootCall e {seedEmbed hF e}
  have hf : (P.data c).focus = {e.val} := seed_single_focus hF e
  have hpa : (P.data c).parent = none := rfl
  have hEq (v : Fin d → ℝ) (hv : Function.Injective v) (hn : ∀ j, v j ≠ t) :
      ChronologicalScan.focusAlive g (actualQueryOrder label v) (queryClock label v) (P.data c).focus t ↔
      e.val ∈ (scan g (openedOrder S.toList (queryClock label v) t)).1 := by
    rw [hf]
    unfold ChronologicalScan.focusAlive ChronologicalScan.untouched actualQueryOrder
    rw [before_cutoff_prefix S.toList (queryClock label v) (Finset.nodup_toList _)
      (queryClock_inj label v hv) ht]
    · simp
    · intro U hU
      have hU' := Finset.mem_toList.mp hU
      simpa only [queryClock,rosterClock,dif_pos hU'] using hn (label.symm ⟨U,hU'⟩)
  have hOcc (a b : Fin d → ℝ) (ha : Function.Injective a) (hb : Function.Injective b)
      (ha1 : ∀ j, a j ≤ 1) (hb1 : ∀ j, b j ≤ 1)
      (hat : ∀ j, a j ≠ t) (hbt : ∀ j, b j ≠ t)
      (hAb : ∀ j, j ≠ i → a j = b j)
      (hA : e.val ∈ (scan g (openedOrder S.toList (queryClock label a) t)).1)
      (hB : e.val ∉ (scan g (openedOrder S.toList (queryClock label b) t)).1) :
      ∃ path, PairedPivotPath (P.catalog ∘ P.next) P.kind (label i).val
        (S.card+1) (queryClock label a ∘ P.kind) (queryClock label b ∘ P.kind)
        t (P.catalog c) path := by
    have h := physical_paired_pivot_full_fuel P hg (queryClock label a) (queryClock label b)
      (label i).val (queryClock_only_changed_type label i a b hAb)
      (actualQueryOrder label a) (actualQueryOrder label b)
      (actualQueryOrder_perm label a ha1) (actualQueryOrder_perm label b hb1)
      (openedOrder_sorted (Finset.nodup_toList _) _ (queryClock_inj label a ha) 1)
      (openedOrder_sorted (Finset.nodup_toList _) _ (queryClock_inj label b hb) 1)
      c t hpa ((hEq a ha hat).mpr hA) (fun h => hB ((hEq b hb hbt).mp h))
    simpa only [Finset.length_toList] using h
  change pind (e.val ∈ (scan g (openedOrder S.toList (queryClock label x) t)).1) ≠
    pind (e.val ∈ (scan g (openedOrder S.toList (queryClock label y) t)).1) at hDiff
  change (∃ _, _) ∨ (∃ _, _)
  by_cases ha : e.val ∈ (scan g (openedOrder S.toList (queryClock label x) t)).1 <;>
    by_cases hb : e.val ∈ (scan g (openedOrder S.toList (queryClock label y) t)).1
  · exact (hDiff (by simp only [pind,ha,hb,if_true])).elim
  · exact Or.inl (hOcc x y hx hy hx1 hy1 hxt hyt hAgree ha hb)
  · exact Or.inr (hOcc y x hy hx hy1 hx1 hyt hxt (fun j h => (hAgree j h).symm) hb ha)
  · exact (hDiff (by simp only [pind,ha,hb,if_false])).elim

end
end JSP960.TrueFourCycle

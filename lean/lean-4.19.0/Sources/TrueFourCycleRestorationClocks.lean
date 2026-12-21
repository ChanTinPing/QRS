module

public import TrueFourCycleRimRestoration
@[expose] public section

/-! With all nongate clocks exposed, the surviving rim only tests
selected internal clocks against their actual times of eligibility in
the off world. The two same-chord tests therefore share one random
threshold, not two independent chord lifetimes. -/
namespace JSP960.TrueFourCycle
open TerminalInvariants RemovalProcess RemovalTerminalLaw MeasureTheory Filter Set
open scoped BigOperators ENNReal
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance : BEq Edge := instBEqOfDecidableEq

private theorem strict_sorted_perm_unique (clock : Offer → ℝ) {A B : List Offer}
    (hP : A.Perm B) (ha : A.Pairwise (fun u v => clock u < clock v))
    (hb : B.Pairwise (fun u v => clock u < clock v)) : A = B := by
  let r (u v : Offer) : Prop := clock u < clock v ∨ u = v
  letI : IsAntisymm Offer r := ⟨by
    intro u v huv hvu
    rcases huv with h | h
    · rcases hvu with h' | h'
      · exact (lt_asymm h h').elim
      · exact h'.symm
    · exact h⟩
  exact List.eq_of_perm_of_sorted (r:=r) hP (ha.imp Or.inl) (hb.imp Or.inl)

theorem openedOrder_remove_internal (R : List Offer) (c c₀ : Offer → ℝ)
    (off : Offer → Bool) (hR : R.Nodup)
    (hi : InjOn c {v | v ∈ R}) (hag : ∀ u ∈ R, off u = false → c u = c₀ u)
    (t : ℝ) :
    (openedOrder R c t).filter (fun u => !off u) =
      openedOrder (R.filter (fun u => !off u)) c₀ t := by
  let R₀ := R.filter (fun u => !off u)
  have h₀ : R₀.Nodup := hR.filter _
  have hm (u : Offer) : u ∈ R₀ ↔ u ∈ R ∧ off u = false := by simp [R₀]
  have hi₀ : InjOn c₀ {v | v ∈ R₀} := by
    intro u hu v hv hEq
    have hu' := (hm u).mp hu
    have hv' := (hm v).mp hv
    exact hi hu'.1 hv'.1 (by rw [hag u hu'.1 hu'.2,hag v hv'.1 hv'.2]; exact hEq)
  apply strict_sorted_perm_unique c₀
  · apply (List.perm_ext_iff_of_nodup ((openedOrder_nodup hR c t).filter _)
      (openedOrder_nodup h₀ c₀ t)).mpr
    intro u
    simp only [List.mem_filter,Bool.not_eq_true',mem_openedOrder,hm]
    exact ⟨fun ⟨⟨hu,hle⟩,hOff⟩ => ⟨⟨hu,hOff⟩,by rwa [← hag u hu hOff]⟩,
      fun ⟨⟨hu,hOff⟩,hle⟩ => ⟨⟨hu,by rwa [hag u hu hOff]⟩, hOff⟩⟩
  · apply ((openedOrder_sorted hR c hi t).filter _).imp_of_mem
    intro u v hu hv h
    have hu' := List.mem_filter.mp hu
    have hv' := List.mem_filter.mp hv
    have hUm := (mem_openedOrder R c t u).mp hu'.1
    have hVm := (mem_openedOrder R c t v).mp hv'.1
    rw [← hag u hUm.1 (by simpa using hu'.2),← hag v hVm.1 (by simpa using hv'.2)]
    exact h
  · exact openedOrder_sorted h₀ c₀ hi₀ t

private theorem gate_prefix_before (off : Offer → Bool)
    (c c₀ : Offer → ℝ) (past rest : List Offer) (T : Offer)
    (hs : (past ++ T :: rest).Pairwise (fun u v => c u < c v))
    (hag : ∀ u ∈ (past ++ T :: rest).filter (fun u => !off u), c u = c₀ u) :
    (past.filter (fun u => !off u)) =
      beforeClock c₀ ((past ++ T :: rest).filter (fun u => !off u)) (c T) := by
  have hP (u : Offer) (hu : u ∈ past.filter (fun u => !off u)) :
      c₀ u < c T := by
    have hm := List.mem_filter.mp hu
    rw [← hag u (List.mem_filter.mpr ⟨List.mem_append_left _ hm.1,hm.2⟩)]
    exact (List.pairwise_append.mp hs).2.2 _ hm.1 _ (by simp)
  have hQ (u : Offer) (hu : u ∈ (T :: rest).filter (fun u => !off u)) :
      ¬ c₀ u < c T := by
    have hm := List.mem_filter.mp hu
    rw [← hag u (List.mem_filter.mpr ⟨List.mem_append_right _ hm.1,hm.2⟩)]
    rcases List.mem_cons.mp hm.1 with he | he
    · subst u
      exact lt_irrefl _
    · exact not_lt_of_gt ((List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 _ he)
  have ha : ((past.filter (fun u => !off u)).filter (fun u => decide (c₀ u < c T))) =
      past.filter (fun u => !off u) := List.filter_eq_self.mpr (fun u hu => decide_eq_true (hP u hu))
  have hb : (((T :: rest).filter (fun u => !off u)).filter (fun u => decide (c₀ u < c T))) =
      [] := List.filter_eq_nil_iff.mpr (fun u hu hu' => hQ u hu (of_decide_eq_true hu'))
  unfold beforeClock
  rw [List.filter_append,List.filter_append,ha,hb,List.append_nil]

/-- Genuine chronological positive event conditional on any tie-free
assignment of the restored clocks. The off list is formed with only
the named exclusions, and uses the same ordinary priorities. -/
theorem actual_rim_restore_clockwise (R : List Offer) (c c₀ : Offer → ℝ)
    (off : Offer → Bool) (target : List Edge) (g : Graph) (hg : g.Nodup)
    (hR : R.Nodup) (hi : InjOn c {v | v ∈ R})
    (hag : ∀ u ∈ R, off u = false → c u = c₀ u)
    (hTouch : ∀ T ∈ R, off T = true → ∃ e ∈ target, e ∈ T.edges) (t : ℝ) :
    let ordinary := openedOrder (R.filter (fun u => !off u)) c₀ t
    (∀ e ∈ target, e ∈ (scan g (openedOrder R c t)).1) ↔
      (∀ e ∈ target, e ∈ (scan g ordinary).1) ∧
        ∀ T ∈ R, off T = true → c T ∈ safeClockSet g c₀ ordinary t T := by
  dsimp only
  let L := openedOrder R c t
  let ordinary := openedOrder (R.filter (fun u => !off u)) c₀ t
  have hOrd : L.filter (fun u => !off u) = ordinary :=
    openedOrder_remove_internal R c c₀ off hR hi hag t
  have hs := openedOrder_sorted hR c hi t
  have hpre (past rest : List Offer) (T : Offer) (he : L = past ++ T :: rest) :
      past.filter (fun u => !off u) = beforeClock c₀ ordinary (c T) := by
    rw [← hOrd, he]
    apply gate_prefix_before off c c₀ past rest T (he ▸ hs)
    intro u hu
    have hu' := List.mem_filter.mp hu
    have huR := (mem_openedOrder R c t u).mp (he.symm ▸ hu'.1 : u ∈ L)
    exact hag u huR.1 (by simpa using hu'.2)
  rw [rim_survival_restore_iff_prefix off target g hg L
    (fun T h => hTouch T ((mem_openedOrder R c t T).mp h).1)]
  unfold offPrefix
  rw [hOrd]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · intro h T hTR hOff
    by_cases ht : c T ≤ t
    · have hIn := (mem_openedOrder R c t T).mpr ⟨hTR,ht⟩
      obtain ⟨past,rest,he⟩ := List.mem_iff_append.mp hIn
      right
      have hh := h past T rest he hOff
      rw [hpre past rest T he] at hh
      exact hh
    · exact Or.inl (lt_of_not_ge ht)
  · intro h past T rest he hT
    have hIn : T ∈ L := he.symm ▸ List.mem_append_right _ (by simp)
    have hR' := (mem_openedOrder R c t T).mp hIn
    have hh := h T hR'.1 hT
    rw [hpre past rest T he]
    exact hh.elim (fun hh => (not_lt_of_ge hR'.2 hh).elim) id

/-- Exact conditional probability after exposing all ordinary priorities
but before exposing any marked gate priority. Products are over the
selected gates only, and the indicator is the actual off rim survival. -/
theorem actual_rim_restore_product {J : Type*} [Fintype J]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (R : List Offer) (off : Offer → Bool) (target : List Edge) (g : Graph)
    (hg : g.Nodup) (hR : R.Nodup)
    (hTouch : ∀ T ∈ R, off T = true → ∃ e ∈ target, e ∈ T.edges)
    (label : J → Offer)
    (hLabels : ∀ T, (T ∈ R ∧ off T = true) ↔ ∃ j, label j = T)
    (c₀ : Offer → ℝ) (c : (J → ℝ) → Offer → ℝ) (t : ℝ)
    (hOrd : ∀ x u, u ∈ R → off u = false → c x u = c₀ u)
    (hLabelClock : ∀ x j, c x (label j) = x j)
    (hTies : ∀ᵐ x ∂(PriorityClockLaw.clockMeasure μ), InjOn (c x) {u | u ∈ R}) :
    let ordinary := openedOrder (R.filter (fun u => !off u)) c₀ t
    PriorityClockLaw.clockMeasure μ
      {x | ∀ e ∈ target, e ∈ (scan g (openedOrder R (c x) t)).1} =
      if (∀ e ∈ target, e ∈ (scan g ordinary).1) then
        ∏ j, μ (safeClockSet g c₀ ordinary t (label j)) else 0 := by
  dsimp only
  let ordinary := openedOrder (R.filter (fun u => !off u)) c₀ t
  by_cases h : ∀ e ∈ target, e ∈ (scan g ordinary).1
  · rw [if_pos h,← safe_clock_product μ g c₀ ordinary t label]
    apply measure_congr
    filter_upwards [hTies] with x hx
    apply propext
    change (∀ e ∈ target, e ∈ (scan g (openedOrder R (c x) t)).1) ↔
      ∀ j, x j ∈ safeClockSet g c₀ ordinary t (label j)
    have he := actual_rim_restore_clockwise R (c x) c₀ off target g hg hR hx (hOrd x) hTouch t
    dsimp only at he
    rw [he]
    change (_ ∧ _) ↔ _
    rw [and_iff_right h]
    constructor
    · intro H j
      obtain ⟨hj₁,hj₂⟩ := (hLabels (label j)).mpr ⟨j,rfl⟩
      exact hLabelClock x j ▸ H (label j) hj₁ hj₂
    · intro H T₀ hT₁ hT₂
      obtain ⟨j,hj⟩ := (hLabels T₀).mp ⟨hT₁,hT₂⟩
      subst T₀
      rw [hLabelClock]
      exact H j
  · rw [if_neg h,← measure_empty (μ:=PriorityClockLaw.clockMeasure (I:=J) μ)]
    apply measure_congr
    filter_upwards [hTies] with x hx
    apply propext
    change (∀ e ∈ target, e ∈ (scan g (openedOrder R (c x) t)).1) ↔ False
    have he := actual_rim_restore_clockwise R (c x) c₀ off target g hg hR hx (hOrd x) hTouch t
    dsimp only at he
    rw [he]
    exact ⟨fun hh => h hh.1,False.elim⟩

end
end JSP960.TrueFourCycle

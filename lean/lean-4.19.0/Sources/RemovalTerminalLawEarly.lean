module

public import RemovalTerminalLawPrefix
public import RemovalPriorityLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

/-! Exact early target survival under a protected scan. -/
namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess

local instance : BEq Edge := instBEqOfDecidableEq

/-- True exactly when an offer deletes at least one target edge if accepted. -/
def touches (target : List Edge) (t : Offer) : Bool :=
  t.edges.any fun e => decide (e ∈ target)

theorem touches_iff {target : List Edge} {t : Offer} :
    touches target t = true ↔ ∃ e ∈ t.edges, e ∈ target := by
  simp [touches]

/-- Process the ordinary offers alone; a protected proposal is safe if
    its triangle was already dead in this suppressed process. -/
def protectedSafe (target : List Edge) : Graph → List Offer → Prop
  | _, [] => True
  | g, t :: ts =>
    if touches target t then
      ¬Eligible g t ∧ protectedSafe target g ts
    else if Eligible g t then protectedSafe target (removeOffer g t) ts
    else protectedSafe target g ts

theorem remove_preserves_untouched {t : Offer} {g : Graph} {e : Edge}
    (he : e ∈ g) (hn : e ∉ t.edges) : e ∈ removeOffer g t := by
  have h₁ : e ≠ (t.a,t.b) := fun h => hn (h ▸ (by simp [Offer.edges] : (t.a,t.b) ∈ t.edges))
  have h₂ : e ≠ (t.b,t.c) := fun h => hn (h ▸ (by simp [Offer.edges] : (t.b,t.c) ∈ t.edges))
  have h₃ : e ≠ (t.a,t.c) := fun h => hn (h ▸ (by simp [Offer.edges] : (t.a,t.c) ∈ t.edges))
  unfold removeOffer
  simpa [List.mem_erase_of_ne, h₁, h₂, h₃] using he

/-- Exact pathwise survival test. On the event that every target edge remains,
    every target-touching proposal must have been dead even in the path
    which ignores such proposals; conversely that deadness suffices. -/
theorem target_survives_iff_protectedSafe (target : List Edge) (g : Graph)
    (hg : g.Nodup) (hi : ∀ e ∈ target, e ∈ g) (order : List Offer) :
    (∀ e ∈ target, e ∈ (scan g order).1) ↔ protectedSafe target g order := by
  induction order generalizing g with
  | nil => exact ⟨fun _ => trivial, fun _ => hi⟩
  | cons t ts ih =>
    by_cases ht : touches target t = true
    · by_cases h : Eligible g t
      · obtain ⟨e, het, he⟩ := touches_iff.mp ht
        constructor
        · intro hf
          have hmem : e ∈ (scan (removeOffer g t) ts).1 := by simpa [scan, h] using hf e he
          exact False.elim (not_mem_remove_of_touched hg het (mem_of_mem_scan _ _ hmem))
        · simp [protectedSafe, ht, h]
      · simpa [scan, protectedSafe, ht, h] using ih g hg hi
    · by_cases h : Eligible g t
      · have hi' : ∀ e ∈ target, e ∈ removeOffer g t := by
          intro e he
          refine remove_preserves_untouched (hi e he) fun hm => ht ?_
          exact touches_iff.mpr ⟨e, hm, he⟩
        simpa [scan, protectedSafe, ht, h] using ih (removeOffer g t) (remove_nodup hg t) hi'
      · simpa [scan, protectedSafe, ht, h] using ih g hg hi

/-- A proposal that never intersects the target can be processed without
    affecting membership of any of its target edges. -/
theorem target_survives_if_no_touches (target : List Edge) (g : Graph)
    (hg : g.Nodup) (hi : ∀ e ∈ target, e ∈ g) (order : List Offer)
    (ht : ∀ t ∈ order, touches target t = false) : ∀ e ∈ target, e ∈ (scan g order).1 := by
  apply (target_survives_iff_protectedSafe target g hg hi order).mpr
  clear hg hi
  induction order generalizing g with
  | nil => simp [protectedSafe]
  | cons t ts ih =>
    by_cases h : Eligible g t
    · simp [protectedSafe, ht t (by simp), h,
        ih (removeOffer g t) (fun u hu => ht u (by simp [hu]))]
    · simp [protectedSafe, ht t (by simp), h, ih g (fun u hu => ht u (by simp [hu]))]


/-- The real resource path driven only by the offers that do not touch the
    target. The protected clock times are not inputs to that path. -/
def ordinaryPrefixGraph (target : List Edge) (g : Graph) (order : List Offer) : Graph :=
  (scan g (order.filter fun t => !touches target t)).1

private theorem ordinaryPrefixGraph_cons (target : List Edge) (g : Graph)
    (t : Offer) (ts : List Offer) :
    ordinaryPrefixGraph target g (t :: ts) =
      ordinaryPrefixGraph target
        (if !touches target t && decide (Eligible g t) then removeOffer g t else g) ts := by
  by_cases ht : touches target t = true <;> by_cases h : Eligible g t <;>
    simp [ordinaryPrefixGraph, ht, h, scan]

/-- Test each protected proposal against just the ordinary proposals prior
    to it. No acceptance outcome from another protected proposal is read. -/
theorem protectedSafe_iff_each_time (target : List Edge) (g : Graph) (order : List Offer) :
    protectedSafe target g order ↔
      ∀ past t rest, order = past ++ t :: rest → touches target t = true →
        ¬Eligible (ordinaryPrefixGraph target g past) t := by
  induction order generalizing g with
  | nil =>
    simp only [protectedSafe, true_iff]
    intro past t rest h
    cases past <;> simp at h
  | cons u us ih =>
    let g' := if !touches target u && decide (Eligible g u) then removeOffer g u else g
    have hs : protectedSafe target g (u :: us) ↔
        (touches target u = true → ¬Eligible g u) ∧ protectedSafe target g' us := by
      by_cases ht : touches target u = true <;> by_cases h : Eligible g u <;>
        simp [protectedSafe, ht, h, g']
    rw [hs, ih]
    constructor
    · intro h past t rest he ht
      cases past with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at he
        exact he.1 ▸ h.1 (he.1 ▸ ht)
      | cons p ps =>
        simp only [List.cons_append, List.cons.injEq] at he
        rcases he with ⟨rfl, he⟩
        rw [ordinaryPrefixGraph_cons]
        exact h.2 ps t rest he ht
    · intro h
      constructor
      · exact h [] u us rfl
      · intro past t rest he ht
        have hh := h (u :: past) t rest (by simp [he]) ht
        rw [ordinaryPrefixGraph_cons] at hh
        exact hh


/-- Fixed ordinary-clock history, observed at a variable cutoff. -/
noncomputable def beforeClock (clock : Offer → ℝ) (ordinary : List Offer) (a : ℝ) : List Offer :=
  ordinary.filter fun u => decide (clock u < a)

/-- A protected clock is harmless if not yet opened, or if its triangle
    has already died in the ordinary-only chronological scan. -/
def safeClockSet (g : Graph) (clock : Offer → ℝ)
    (ordinary : List Offer) (s : ℝ) (t : Offer) : Set ℝ :=
  {a | s < a ∨ ¬Eligible (scan g (beforeClock clock ordinary a)).1 t}

private theorem sorted_clock_unique (clock : Offer → ℝ) {a b : List Offer}
    (hp : a.Perm b) (ha : a.Pairwise (fun u v => clock u < clock v))
    (hb : b.Pairwise (fun u v => clock u < clock v)) : a = b := by
  classical
  induction a generalizing b with
  | nil => exact hp.symm.eq_nil.symm
  | cons u us ih =>
    cases b with
    | nil => have hh := hp.length_eq; simp at hh
    | cons v vs =>
      have huv : u = v := by
        by_contra hne
        have hu : u ∈ vs := by
          simpa [hne] using hp.mem_iff.mp (List.mem_cons_self : u ∈ u :: us)
        have hv : v ∈ us := by
          simpa [Ne.symm hne] using hp.mem_iff.mpr (List.mem_cons_self : v ∈ v :: vs)
        exact (not_lt_of_gt ((List.pairwise_cons.mp ha).1 _ hv))
          ((List.pairwise_cons.mp hb).1 _ hu)
      subst v
      exact congrArg (List.cons u) (ih hp.cons_inv (List.pairwise_cons.mp ha).2
        (List.pairwise_cons.mp hb).2)

private theorem beforeProtected_eq (target : List Edge) (clock : Offer → ℝ)
    (roster : List Offer)
    (order ordinary : List Offer) (hn : order.Nodup) (hno : ordinary.Nodup)
    (hs : order.Pairwise (fun u v => clock u < clock v))
    (hso : ordinary.Pairwise (fun u v => clock u < clock v))
    (s : ℝ)
    (horder : ∀ t, t ∈ order ↔ t ∈ roster ∧ clock t ≤ s)
    (hord : ∀ t, t ∈ ordinary ↔ t ∈ roster ∧ clock t ≤ s ∧ touches target t = false)
    (past : List Offer) (t : Offer) (rest : List Offer)
    (h : order = past ++ t :: rest) :
    past.filter (fun u => !touches target u) = beforeClock clock ordinary (clock t) := by
  classical
  have hp : past.Nodup := (List.nodup_append.mp (h ▸ hn)).1
  have hs' := List.pairwise_append.mp (h ▸ hs)
  have hm : (past.filter fun u => !touches target u).Perm
      (beforeClock clock ordinary (clock t)) := by
    apply (List.perm_ext_iff_of_nodup (hp.filter _) (hno.filter _)).mpr
    intro u
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_true_eq, hord]
    constructor
    · rintro ⟨hu, hut⟩
      have hc := (horder u).mp (h.symm ▸ List.mem_append_left _ hu)
      exact ⟨⟨hc.1, hc.2, hut⟩, hs'.2.2 _ hu _ (by simp)⟩
    · rintro ⟨⟨hur, hus, hut⟩, hutime⟩
      have hu : u ∈ past ++ t :: rest := h ▸ ((horder u).mpr ⟨hur, hus⟩)
      refine ⟨?_, hut⟩
      rcases List.mem_append.mp hu with hpast | hlater
      · exact hpast
      · rcases List.mem_cons.mp hlater with rfl | hrest
        · exact False.elim (lt_irrefl _ hutime)
        · exact False.elim ((not_lt_of_gt ((List.pairwise_cons.mp hs'.2.1).1 _ hrest)) hutime)
  exact sorted_clock_unique clock hm (hs'.1.filter _) (hso.filter _)

/-- For a genuine time-sorted scan of all opened proposals, survival of
    initially present seeds is exactly a separate safe-window test on each
    target-touching clock. Fixing the ordinary list makes each test univariate. -/
theorem target_survives_iff_safe_clocks (target : List Edge) (g : Graph)
    (hg : g.Nodup) (hi : ∀ e ∈ target, e ∈ g)
    (clock : Offer → ℝ) (roster : List Offer)
    (order ordinary : List Offer) (hn : order.Nodup) (hno : ordinary.Nodup)
    (hs : order.Pairwise (fun u v => clock u < clock v))
    (hso : ordinary.Pairwise (fun u v => clock u < clock v))
    (s : ℝ)
    (horder : ∀ t, t ∈ order ↔ t ∈ roster ∧ clock t ≤ s)
    (hord : ∀ t, t ∈ ordinary ↔ t ∈ roster ∧ clock t ≤ s ∧ touches target t = false) :
    (∀ e ∈ target, e ∈ (scan g order).1) ↔
      ∀ t ∈ roster, touches target t = true →
        clock t ∈ safeClockSet g clock ordinary s t := by
  rw [target_survives_iff_protectedSafe target g hg hi, protectedSafe_iff_each_time]
  constructor
  · intro h t ht htouch
    by_cases hlate : s < clock t
    · exact Or.inl hlate
    · obtain ⟨past, rest, hsplit⟩ := List.mem_iff_append.mp
        ((horder t).mpr ⟨ht, le_of_not_gt hlate⟩)
      have hh := h past t rest hsplit htouch
      unfold ordinaryPrefixGraph at hh
      rw [beforeProtected_eq target clock roster order ordinary hn hno hs hso s horder hord
        past t rest hsplit] at hh
      exact Or.inr hh
  · intro h past t rest hsplit htouch
    have hmem := (horder t).mp (hsplit.symm ▸ (by simp : t ∈ past ++ t :: rest))
    have hv := h t hmem.1 htouch
    unfold ordinaryPrefixGraph
    rw [beforeProtected_eq target clock roster order ordinary hn hno hs hso s horder hord
      past t rest hsplit]
    exact hv.resolve_left (not_lt_of_ge hmem.2)


open MeasureTheory Set PriorityClockLaw
open scoped BigOperators ENNReal

/-- The test against the ordinary prefix at a given input time is measurable,
    for an arbitrary path observable, since the ordinary list is finite. -/
theorem measurable_beforeClock_test (clock : Offer → ℝ)
    (ordinary : List Offer) (P : List Offer → Prop) :
    MeasurableSet {a : ℝ | P (beforeClock clock ordinary a)} := by
  classical
  induction ordinary generalizing P with
  | nil =>
    by_cases h : P []
    · simp [beforeClock, h]
    · simp [beforeClock, h]
  | cons t ts ih =>
    have h : {a : ℝ | P (beforeClock clock (t :: ts) a)} =
      (Ioi (clock t) ∩ {a : ℝ | P (t :: beforeClock clock ts a)}) ∪
      (Iic (clock t) ∩ {a : ℝ | P (beforeClock clock ts a)}) := by
      ext a
      by_cases ha : clock t < a
      · simp [beforeClock, ha, not_le_of_gt ha]
      · simp [beforeClock, ha, le_of_not_gt ha]
    rw [h]
    exact (measurableSet_Ioi.inter (ih (fun xs => P (t :: xs)))).union
      (measurableSet_Iic.inter (ih P))

theorem measurable_safeClockSet (g : Graph) (clock : Offer → ℝ)
    (ordinary : List Offer) (s : ℝ) (t : Offer) :
    MeasurableSet (safeClockSet g clock ordinary s t) :=
  (measurableSet_Ioi : MeasurableSet (Ioi s)).union
    (measurable_beforeClock_test clock ordinary fun xs => ¬Eligible (scan g xs).1 t)

/-- Product of the genuine one-clock likelihoods when the ordinary history
    is held fixed. The protected roster may be all target-touching triangles. -/
theorem safe_clock_product {J : Type*} [Fintype J] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer) (s : ℝ)
    (label : J → Offer) :
    clockMeasure μ {x : J → ℝ | ∀ j, x j ∈ safeClockSet g clock ordinary s (label j)} =
      ∏ j, μ (safeClockSet g clock ordinary s (label j)) := by
  have h : {x : J → ℝ | ∀ j, x j ∈ safeClockSet g clock ordinary s (label j)} =
      Set.univ.pi (fun j => safeClockSet g clock ordinary s (label j)) := by
    ext x
    simp
  rw [h, clockMeasure, Measure.pi_pi]

/-- The exact protected likelihood is at least the event that all protected
    clocks remain unopened. This weaker estimate is only a raw early bound. -/
theorem safe_clock_product_lower {J : Type*} [Fintype J] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer) (s : ℝ)
    (label : J → Offer) :
    (μ (Ioi s)) ^ Fintype.card J ≤
      clockMeasure μ {x : J → ℝ | ∀ j, x j ∈ safeClockSet g clock ordinary s (label j)} := by
  rw [safe_clock_product]
  calc
    (μ (Ioi s)) ^ Fintype.card J = ∏ _ : J, μ (Ioi s) := by simp
    _ ≤ _ := ?_
  exact Finset.prod_le_prod fun j _ => measure_mono fun _ ha => Or.inl ha


/-- Actual chronological scan of the offers whose clocks have opened. -/
noncomputable def openedOrder (roster : List Offer) (clock : Offer → ℝ) (s : ℝ) : List Offer :=
  (roster.filter fun u => decide (clock u ≤ s)).mergeSort
    (fun u v => decide (clock u ≤ clock v))

theorem mem_openedOrder (roster : List Offer) (clock : Offer → ℝ) (s : ℝ) (t : Offer) :
    t ∈ openedOrder roster clock s ↔ t ∈ roster ∧ clock t ≤ s := by
  rw [openedOrder, (List.mergeSort_perm _ _).mem_iff, List.mem_filter, decide_eq_true_eq]

theorem openedOrder_nodup {roster : List Offer} (hr : roster.Nodup)
    (clock : Offer → ℝ) (s : ℝ) :
    (openedOrder roster clock s).Nodup :=
  (List.mergeSort_perm _ _).symm.nodup (hr.filter _)

theorem openedOrder_sorted {roster : List Offer} (hr : roster.Nodup)
    (clock : Offer → ℝ) (hc : Set.InjOn clock {t | t ∈ roster}) (s : ℝ) :
    (openedOrder roster clock s).Pairwise (fun u v => clock u < clock v) := by
  have hle : (openedOrder roster clock s).Pairwise (fun u v => clock u ≤ clock v) := by
    unfold openedOrder
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun u v => decide (clock u ≤ clock v))
        (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (fun a b => by simp [le_total]) (roster.filter fun u => decide (clock u ≤ s)))
  have hn := openedOrder_nodup hr clock s
  have hf : (openedOrder roster clock s).Pairwise
      (fun u v => clock u ≤ clock v ∧ u ≠ v) := by
    rw [List.pairwise_iff_getElem] at hle ⊢
    have hn' : (openedOrder roster clock s).Pairwise (· ≠ ·) := hn
    rw [List.pairwise_iff_getElem] at hn'
    exact fun i j hi hj hij => ⟨hle i j hi hj hij, hn' i j hi hj hij⟩
  exact hf.imp_of_mem fun hu hv h =>
    lt_of_le_of_ne h.1 fun he => h.2 (hc ((mem_openedOrder roster clock s _).mp hu).1
      ((mem_openedOrder roster clock s _).mp hv).1 he)

/-- Actual seed-survival probability in a protected-array section, with the
    ordinary clocks fixed. The assembled clock keeps every ordinary clock
    unchanged and assigns the private array to precisely the protected labels. -/
theorem early_seed_probability_given_fixed_ordinary
    {J : Type*} [Fintype J] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (target : List Edge) (g : Graph) (hg : g.Nodup) (hinit : ∀ e ∈ target, e ∈ g)
    (roster : List Offer) (hr : roster.Nodup)
    (ordinary : List Offer) (hno : ordinary.Nodup) (fixed : Offer → ℝ)
    (s : ℝ) (label : J → Offer) (assemble : (J → ℝ) → Offer → ℝ)
    (hprot : ∀ t, (t ∈ roster ∧ touches target t = true) ↔ ∃ j, label j = t)
    (hdata : ∀ x j, assemble x (label j) = x j)
    (hfix : ∀ x t, touches target t = false → assemble x t = fixed t)
    (hord : ∀ t, t ∈ ordinary ↔ t ∈ roster ∧ fixed t ≤ s ∧ touches target t = false)
    (hso : ordinary.Pairwise (fun u v => fixed u < fixed v))
    (hnt : ∀ᵐ x : J → ℝ ∂clockMeasure μ, Set.InjOn (assemble x) {t | t ∈ roster}) :
    clockMeasure μ {x : J → ℝ | ∀ e ∈ target,
      e ∈ (scan g (openedOrder roster (assemble x) s)).1} =
      ∏ j, μ (safeClockSet g fixed ordinary s (label j)) := by
  rw [← safe_clock_product]
  apply measure_congr
  filter_upwards [hnt] with x hcx
  have ho : ∀ t, t ∈ ordinary ↔ t ∈ roster ∧ assemble x t ≤ s ∧ touches target t = false := by
    intro t
    by_cases ht : touches target t = false
    · simpa [hfix x t ht] using hord t
    · simp [hord, ht]
  have hs : ordinary.Pairwise (fun u v => assemble x u < assemble x v) :=
    hso.imp_of_mem fun hu hv h => by
      rwa [hfix x _ ((hord _).mp hu).2.2, hfix x _ ((hord _).mp hv).2.2]
  have hfilter (a : ℝ) : beforeClock (assemble x) ordinary a = beforeClock fixed ordinary a := by
    apply List.filter_congr
    intro t ht
    rw [hfix x _ ((hord _).mp ht).2.2]

  change (∀ e ∈ target, e ∈ (scan g (openedOrder roster (assemble x) s)).1) ↔
      ∀ j, x j ∈ safeClockSet g fixed ordinary s (label j)
  rw [target_survives_iff_safe_clocks target g hg hinit (assemble x) roster _ ordinary
    (openedOrder_nodup hr _ _) hno (openedOrder_sorted hr _ hcx _) hs s (mem_openedOrder _ _ _) ho]
  constructor
  · intro h j
    have hj := (hprot (label j)).mpr ⟨j, rfl⟩
    have hp := h _ hj.1 hj.2
    simpa only [safeClockSet, hdata, hfilter] using hp
  · intro h t ht htouch
    obtain ⟨j, rfl⟩ := (hprot t).mp ⟨ht, htouch⟩
    simpa only [safeClockSet, hdata, hfilter] using h j


/-- Replace exactly the specified protected clock coordinates. -/
noncomputable def assembleProtected {J : Type*} (fixed : Offer → ℝ)
    (label : J → Offer) (x : J → ℝ) (t : Offer) : ℝ := by
  classical
  exact if h : ∃ j, label j = t then x h.choose else fixed t

theorem assembleProtected_label {J : Type*} (fixed : Offer → ℝ)
    (label : J → Offer) (hl : Function.Injective label) (x : J → ℝ) (j : J) :
    assembleProtected fixed label x (label j) = x j := by
  classical
  unfold assembleProtected
  have h : ∃ i, label i = label j := ⟨j, rfl⟩
  rw [dite_eq_left h, (hl h.choose_spec)]

theorem assembleProtected_ordinary {J : Type*} (fixed : Offer → ℝ)
    (label : J → Offer) (x : J → ℝ) (t : Offer) (ht : ¬ ∃ j, label j = t) :
    assembleProtected fixed label x t = fixed t := by
  classical
  simp [assembleProtected, ht]

/-- No protected/protected or protected/ordinary ties occur almost surely;
    any finite ordinary roster with distinct clocks can be held fixed.
    This avoids taking ratios of zero-mass continuous history points. -/
theorem ae_assembleProtected_no_ties {J : Type*} [Fintype J]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (roster : List Offer) (target : List Edge) (fixed : Offer → ℝ)
    (label : J → Offer) (hl : Function.Injective label)
    (hprot : ∀ t, (t ∈ roster ∧ touches target t = true) ↔ ∃ j, label j = t)
    (hfixed : Set.InjOn fixed {t | t ∈ roster ∧ touches target t = false}) :
    ∀ᵐ x : J → ℝ ∂clockMeasure μ, Set.InjOn (assembleProtected fixed label x) {t | t ∈ roster} := by
  classical
  have havo : ∀ᵐ x : J → ℝ ∂clockMeasure μ,
      ∀ j (t : roster.toFinset), x j ≠ fixed t.val := by
    simp only [ae_all_iff]
    intro j t
    exact Measure.ae_eval_ne (fun _ : J => μ) j (fixed t.val)
  filter_upwards [ae_injective (I := J) μ, havo] with x hx havoid
  intro t ht u hu htu
  by_cases h1 : ∃ j, label j = t
  · obtain ⟨j, rfl⟩ := h1
    rw [assembleProtected_label fixed label hl] at htu
    by_cases h2 : ∃ j, label j = u
    · obtain ⟨k, rfl⟩ := h2
      rw [assembleProtected_label fixed label hl] at htu
      exact congrArg label (hx htu)
    · rw [assembleProtected_ordinary fixed label x u h2] at htu
      exact (havoid j ⟨u, List.mem_toFinset.mpr hu⟩ htu).elim
  · rw [assembleProtected_ordinary fixed label x t h1] at htu
    by_cases h2 : ∃ j, label j = u
    · obtain ⟨j, rfl⟩ := h2
      rw [assembleProtected_label fixed label hl] at htu
      exact (havoid j ⟨t, List.mem_toFinset.mpr ht⟩ htu.symm).elim
    · rw [assembleProtected_ordinary fixed label x u h2] at htu
      have hf (v : Offer) (hv : v ∈ roster) (h : ¬∃ j, label j = v) :
          touches target v = false := by
        cases htv : touches target v
        · rfl
        · exact (h ((hprot v).mp ⟨hv, htv⟩)).elim
      exact hfixed ⟨ht, hf t ht h1⟩ ⟨hu, hf u hu h2⟩ htu

/-- Exact under the product-law section of a fixed tie-free ordinary
    roster. This is a finite likelihood identity for the true early graph,
    not an independence assertion about the target edges. -/
theorem early_seed_atomless_likelihood {J : Type*} [Fintype J]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (target : List Edge) (g : Graph) (hg : g.Nodup) (hinit : ∀ e ∈ target, e ∈ g)
    (roster : List Offer) (hr : roster.Nodup) (fixed : Offer → ℝ)
    (s : ℝ) (label : J → Offer) (hl : Function.Injective label)
    (hprot : ∀ t, (t ∈ roster ∧ touches target t = true) ↔ ∃ j, label j = t)
    (hfixed : Set.InjOn fixed {t | t ∈ roster ∧ touches target t = false}) :
    let ordinary := openedOrder (roster.filter fun t => !touches target t) fixed s
    clockMeasure μ {x : J → ℝ | ∀ e ∈ target,
      e ∈ (scan g (openedOrder roster (assembleProtected fixed label x) s)).1} =
      ∏ j, μ (safeClockSet g fixed ordinary s (label j)) := by
  dsimp only
  have hnodup := hr.filter (fun t => !touches target t)
  have hi : Set.InjOn fixed {t | t ∈ roster.filter (fun t => !touches target t)} := by
    intro t ht u hu he
    simp only [Set.mem_ofPred_eq, List.mem_filter, Bool.not_eq_true'] at ht hu
    exact hfixed ht hu he
  apply early_seed_probability_given_fixed_ordinary μ target g hg hinit roster hr _
    (openedOrder_nodup hnodup _ _) fixed s label (assembleProtected fixed label) hprot
    (assembleProtected_label fixed label hl)
  · intro x t ht
    exact assembleProtected_ordinary fixed label x t fun h => by
      have he := ((hprot t).mpr h).2
      simp [ht] at he
  · intro t
    simp [mem_openedOrder, and_left_comm, and_comm]
  · exact openedOrder_sorted hnodup fixed hi s
  · exact ae_assembleProtected_no_ties μ roster target fixed label hl hprot hfixed


/-- A product of protected survival factors is determined on the log scale
    by the sum of its failure masses, with explicit squared-mass error. -/
theorem protected_log_product_sandwich {J : Type*} [Fintype J] (q : J → ℝ)
    (hq1 : ∀ j, q j ≤ 1/2) :
    -(∑ j, q j) - 2 * (∑ j, q j ^ 2) ≤ Real.log (∏ j, (1 - q j)) ∧
    Real.log (∏ j, (1 - q j)) ≤ -(∑ j, q j) := by
  have hp (j : J) : 0 < 1 - q j := by linarith [hq1 j]
  rw [Real.log_prod (fun j _ => (hp j).ne')]
  constructor
  · have hl (j : J) : -q j - 2 * q j ^ 2 ≤ Real.log (1 - q j) := by
      apply le_trans _ (Real.one_sub_inv_le_log_of_pos (hp j))
      have hf : (1 - q j)⁻¹ * (1 - q j) = 1 := inv_mul_cancel₀ (hp j).ne'
      apply (le_of_mul_le_mul_right _ (hp j))
      have hc := mul_nonneg (sq_nonneg (q j)) (show 0 ≤ 1 - 2 * q j by linarith [hq1 j])
      nlinarith
    have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => hl j
    simpa only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] using hs
  · have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      Real.log_le_sub_one_of_pos (hp j)
    simpa only [sub_sub_cancel_left, Finset.sum_neg_distrib] using hs


/-- Hazard mass of a protected offer before the cutoff on the ordinary
    trajectory: its own clock opens before either the cutoff or its death. -/
noncomputable def protectedHazard (μ : Measure ℝ) (g : Graph) (clock : Offer → ℝ)
    (ordinary : List Offer) (s : ℝ) (t : Offer) : ℝ :=
  (μ {a | a ≤ s ∧ Eligible (scan g (beforeClock clock ordinary a)).1 t}).toReal

theorem safeClockSet_toReal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer) (s : ℝ) (t : Offer) :
    (μ (safeClockSet g clock ordinary s t)).toReal =
      1 - protectedHazard μ g clock ordinary s t := by
  classical
  have hset : (safeClockSet g clock ordinary s t)ᶜ =
      {a | a ≤ s ∧ Eligible (scan g (beforeClock clock ordinary a)).1 t} := by
    ext a
    simp [safeClockSet, not_lt, not_or]
  have hprob := measure_add_measure_compl (μ := μ) (measurable_safeClockSet g clock ordinary s t)
  have h := congrArg ENNReal.toReal hprob
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measure_univ, ENNReal.toReal_one,
    hset] at h
  unfold protectedHazard
  linarith


section AcceptedIndex

open RemovalPriorityLaw

/-- With no ties in the fixed roster, the shorter clock cutoff is a literal
    prefix of the longer chronological scan. -/
theorem openedOrder_prefix {roster : List Offer} (hr : roster.Nodup) (clock : Offer → ℝ)
    (hc : Set.InjOn clock {t | t ∈ roster}) {s t : ℝ} (hst : s ≤ t) :
    openedOrder roster clock t =
      openedOrder roster clock s ++
        (openedOrder roster clock t).filter (fun u => decide (s < clock u)) := by
  let early := openedOrder roster clock s
  let late := (openedOrder roster clock t).filter (fun u => decide (s < clock u))
  have he : ∀ u, u ∈ early ↔ u ∈ roster ∧ clock u ≤ s := mem_openedOrder _ _ _
  have hl (u : Offer) : u ∈ late ↔ u ∈ roster ∧ clock u ≤ t ∧ s < clock u := by
    simp only [late, List.mem_filter, mem_openedOrder, decide_eq_true_eq, and_assoc]
  have hd : early.Disjoint late := fun _ hu hv =>
    (not_lt_of_ge ((he _).mp hu).2) ((hl _).mp hv).2.2
  have hm : (openedOrder roster clock t).Perm (early ++ late) := by
    apply (List.perm_ext_iff_of_nodup (openedOrder_nodup hr _ _)
      (List.nodup_append.mpr ⟨openedOrder_nodup hr _ _,
        (openedOrder_nodup hr clock t).filter _, fun a ha b hb hab => hd ha (hab ▸ hb)⟩)).mpr
    intro u
    rw [List.mem_append, he, hl, mem_openedOrder]
    constructor
    · intro h
      by_cases hu : clock u ≤ s
      · exact Or.inl ⟨h.1, hu⟩
      · exact Or.inr ⟨h.1, h.2, lt_of_not_ge hu⟩
    · rintro (h|h)
      · exact ⟨h.1, h.2.trans hst⟩
      · exact ⟨h.1, h.2.1⟩
  apply sorted_clock_unique clock hm (openedOrder_sorted hr clock hc t)
  refine List.pairwise_append.mpr ⟨openedOrder_sorted hr clock hc s,
    (openedOrder_sorted hr clock hc t).filter _, ?_⟩
  intro u hu v hv
  exact lt_of_le_of_lt ((he _).mp hu).2 ((hl _).mp hv).2.2

/-- State immediately after the first `k` actual accepted deletions, or the
    terminal state if fewer than `k` offers ever accept. -/
def acceptedIndexedGraph (g : Graph) (full : List Offer) (k : ℕ) : Graph :=
  replay g ((scan g full).2.take k)

private theorem replay_append (g : Graph) (a b : List Offer) :
    replay g (a ++ b) = replay (replay g a) b := by
  induction a generalizing g with
  | nil => rfl
  | cons u us ih => exact ih (removeOffer g u)

private theorem replay_mem_mono (g : Graph) (a : List Offer) {e : Edge} :
    e ∈ replay g a → e ∈ g := by
  induction a generalizing g with
  | nil => exact id
  | cons u us ih =>
    intro h
    exact mem_of_mem_remove (ih _ h)

theorem acceptedIndexedGraph_antitone (g : Graph) (full : List Offer)
    {i j : ℕ} (hij : i ≤ j) {e : Edge} :
    e ∈ acceptedIndexedGraph g full j → e ∈ acceptedIndexedGraph g full i := by
  unfold acceptedIndexedGraph
  let hist := (scan g full).2.take j
  have hh : hist.take i = (scan g full).2.take i := by
    simp [hist, List.take_take, Nat.min_eq_left hij]
  intro he
  rw [← hh]
  change e ∈ replay g hist at he
  rw [← List.take_append_drop i hist, replay_append] at he
  exact replay_mem_mono _ _ he

/-- Equality of the physical cutoff graph and the indexed graph at the
    realized number of accepted proposals, not the raw proposal index. -/
theorem acceptedIndexedGraph_at_prefix (g : Graph) (early late : List Offer) :
    acceptedIndexedGraph g (early ++ late) (scan g early).2.length = (scan g early).1 := by
  unfold acceptedIndexedGraph
  rw [scan_append]
  change replay g (((scan g early).2 ++ _).take (scan g early).2.length) = _
  rw [List.take_append_of_le_length le_rfl, List.take_length, replay_scan]

/-- On a clock realization whose accepted count straddles `k`, graph
    inclusion yields the genuine sandwich for all prescribed seeds. -/
theorem seeds_acceptedIndex_sandwich (target : List Edge) (g : Graph)
    (roster : List Offer) (hr : roster.Nodup) (clock : Offer → ℝ)
    (hc : Set.InjOn clock {t | t ∈ roster})
    {s t final : ℝ} (hst : s ≤ t) (htf : t ≤ final) (k : ℕ)
    (h1 : (scan g (openedOrder roster clock s)).2.length ≤ k)
    (h2 : k ≤ (scan g (openedOrder roster clock t)).2.length) :
    ((∀ e ∈ target, e ∈ (scan g (openedOrder roster clock t)).1) →
      ∀ e ∈ target, e ∈ acceptedIndexedGraph g (openedOrder roster clock final) k) ∧
    ((∀ e ∈ target, e ∈ acceptedIndexedGraph g (openedOrder roster clock final) k) →
      ∀ e ∈ target, e ∈ (scan g (openedOrder roster clock s)).1) := by
  have hs : acceptedIndexedGraph g (openedOrder roster clock final)
        (scan g (openedOrder roster clock s)).2.length =
      (scan g (openedOrder roster clock s)).1 := by
    conv_lhs => arg 2; rw [openedOrder_prefix hr clock hc (hst.trans htf)]
    exact acceptedIndexedGraph_at_prefix _ _ _
  have ht : acceptedIndexedGraph g (openedOrder roster clock final)
        (scan g (openedOrder roster clock t)).2.length =
      (scan g (openedOrder roster clock t)).1 := by
    conv_lhs => arg 2; rw [openedOrder_prefix hr clock hc htf]
    exact acceptedIndexedGraph_at_prefix _ _ _
  constructor
  · intro h e he
    apply acceptedIndexedGraph_antitone g _ h2
    rw [ht]
    exact h e he
  · intro h e he
    rw [← hs]
    exact acceptedIndexedGraph_antitone g _ h1 (h e he)


/-- Weighted bad-event errors in the clock-to-step sandwich. The slow cutoff
    lower loss is weighted by survival at that cutoff; the fast-cutoff upper
    loss is weighted by survival at the indexed state. No estimate that the
    bracket merely holds with probability tending to one suffices on its own
    for relative control of an arbitrary rare seed event. -/
theorem seeds_acceptedIndex_probability_sandwich {Ω : Type*} [MeasurableSpace Ω]
    (law : Measure Ω) (target : List Edge) (g : Graph)
    (roster : List Offer) (hr : roster.Nodup) (clock : Ω → Offer → ℝ)
    {s t final : ℝ} (hst : s ≤ t) (htf : t ≤ final) (k : ℕ)
    (G : Set Ω)
    (hG : ∀ ω ∈ G, Set.InjOn (clock ω) {u | u ∈ roster} ∧
      (scan g (openedOrder roster (clock ω) s)).2.length ≤ k ∧
      k ≤ (scan g (openedOrder roster (clock ω) t)).2.length) :
    let early := {ω | ∀ e ∈ target, e ∈ (scan g (openedOrder roster (clock ω) s)).1}
    let late := {ω | ∀ e ∈ target, e ∈ (scan g (openedOrder roster (clock ω) t)).1}
    let atK := {ω | ∀ e ∈ target,
      e ∈ acceptedIndexedGraph g (openedOrder roster (clock ω) final) k}
    law late ≤ law atK + law (late \ G) ∧
      law atK ≤ law early + law (atK \ G) := by
  let early := {ω | ∀ e ∈ target, e ∈ (scan g (openedOrder roster (clock ω) s)).1}
  let late := {ω | ∀ e ∈ target, e ∈ (scan g (openedOrder roster (clock ω) t)).1}
  let atK := {ω | ∀ e ∈ target,
    e ∈ acceptedIndexedGraph g (openedOrder roster (clock ω) final) k}
  change law late ≤ law atK + law (late \ G) ∧ law atK ≤ law early + law (atK \ G)
  constructor
  · refine (measure_mono (t := atK ∪ (late \ G)) ?_).trans (measure_union_le _ _)
    intro ω hω
    by_cases hgood : ω ∈ G
    · obtain ⟨hi, hleft, hright⟩ := hG ω hgood
      exact Or.inl ((seeds_acceptedIndex_sandwich target g roster hr (clock ω) hi
        hst htf k hleft hright).1 hω)
    · exact Or.inr ⟨hω, hgood⟩
  · refine (measure_mono (t := early ∪ (atK \ G)) ?_).trans (measure_union_le _ _)
    intro ω hω
    by_cases hgood : ω ∈ G
    · obtain ⟨hi, hleft, hright⟩ := hG ω hgood
      exact Or.inl ((seeds_acceptedIndex_sandwich target g roster hr (clock ω) hi
        hst htf k hleft hright).2 hω)
    · exact Or.inr ⟨hω, hgood⟩


/-- Stopping at an actual accepted step does not require an approximate
    deterministic cutoff for the protected survival identity. Choose the
    cutoff just at the kth *ordinary* acceptance. If a protected proposal
    would be accepted earlier, it kills a target before the true kth step.
    Otherwise the two paths agree through that step. -/
theorem target_at_ordinary_stop_iff (target : List Edge) (g : Graph) (hg : g.Nodup)
    (hi : ∀ e ∈ target, e ∈ g) (past : List Offer) (u : Offer)
    (rest : List Offer) (hu : touches target u = false)
    (hlive : Eligible (ordinaryPrefixGraph target g past) u) :
    let k := (scan g (past.filter fun t => !touches target t)).2.length + 1
    (∀ e ∈ target, e ∈ acceptedIndexedGraph g (past ++ u :: rest) k) ↔
      protectedSafe target g (past ++ [u]) := by
  induction past generalizing g with
  | nil =>
    have ho : Eligible g u := hlive
    constructor
    · intro _
      simp [protectedSafe, hu, ho]
    · intro _
      simp only [List.filter_nil, scan, List.length_nil, List.nil_append,
        acceptedIndexedGraph, ite_eq_left ho, List.take_succ_cons, List.take_zero, replay]
      intro e he
      apply remove_preserves_untouched (hi e he)
      intro hut
      have ht := touches_iff.mpr ⟨e, hut, he⟩
      simp [hu] at ht
  | cons t ts ih =>
    by_cases ht : touches target t = true
    · have hl : Eligible (ordinaryPrefixGraph target g ts) u := by
        simpa [ordinaryPrefixGraph, ht] using hlive
      by_cases h : Eligible g t
      · obtain ⟨e, hte, he⟩ := touches_iff.mp ht
        constructor
        · intro hkeep
          have hk := hkeep e he
          simp only [List.filter_cons, ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.cons_append, acceptedIndexedGraph, scan, ite_eq_left h, List.take_succ_cons, replay] at hk
          exact False.elim (not_mem_remove_of_touched hg hte (replay_mem_mono _ _ hk))
        · simp [protectedSafe, ht, h]
      · simpa [ht, h, protectedSafe, acceptedIndexedGraph, scan, List.filter_cons] using ih g hg hi hl
    · by_cases h : Eligible g t
      · have hl : Eligible (ordinaryPrefixGraph target (removeOffer g t) ts) u := by
          simpa [ordinaryPrefixGraph, List.filter_cons, ht, scan, h] using hlive
        have hi' : ∀ e ∈ target, e ∈ removeOffer g t := by
          intro e he
          exact remove_preserves_untouched (hi e he) fun he' =>
            ht (touches_iff.mpr ⟨e, he', he⟩)
        simpa [ht, h, protectedSafe, acceptedIndexedGraph, scan, List.filter_cons,
          Nat.add_comm 1, replay] using ih (removeOffer g t) (remove_nodup hg t) hi' hl
      · have hl : Eligible (ordinaryPrefixGraph target g ts) u := by
          simpa [ordinaryPrefixGraph, List.filter_cons, ht, scan, h] using hlive
        simpa [ht, h, protectedSafe, acceptedIndexedGraph, scan, List.filter_cons] using ih g hg hi hl


/-- Cutting at a unique offer time ends the chronological prefix exactly
    at that offer. -/
theorem openedOrder_eq_past_last {roster : List Offer} (hr : roster.Nodup)
    (clock : Offer → ℝ) (hc : Set.InjOn clock {t | t ∈ roster})
    (final : ℝ) (past : List Offer) (u : Offer) (rest : List Offer)
    (hd : openedOrder roster clock final = past ++ u :: rest) :
    openedOrder roster clock (clock u) = past ++ [u] := by
  have hs := openedOrder_sorted hr clock hc final
  rw [hd] at hs
  have hcases := List.pairwise_append.mp hs
  have hu := (mem_openedOrder roster clock final u).mp (hd.symm ▸ (by simp))
  have hlast : (past ++ [u]).Pairwise (fun a b => clock a < clock b) := by
    refine List.pairwise_append.mpr ⟨hcases.1, by simp, ?_⟩
    intro a ha b hb
    have hbu : b = u := by simpa using hb
    subst b
    exact hcases.2.2 _ ha _ (by simp)
  have hn := openedOrder_nodup hr clock final
  rw [hd] at hn
  have hnlast : (past ++ [u]).Nodup := by
    have h : (past ++ [u] ++ rest).Nodup := by simpa [List.append_assoc] using hn
    exact (List.nodup_append.mp h).1
  have hm : (openedOrder roster clock (clock u)).Perm (past ++ [u]) := by
    apply (List.perm_ext_iff_of_nodup (openedOrder_nodup hr _ _) hnlast).mpr
    intro t
    rw [mem_openedOrder]
    constructor
    · intro ht
      have hall : t ∈ past ++ u :: rest :=
        hd ▸ (mem_openedOrder roster clock final t).mpr ⟨ht.1, ht.2.trans hu.2⟩
      rcases List.mem_append.mp hall with ha | hb
      · exact List.mem_append_left _ ha
      · rcases List.mem_cons.mp hb with rfl | hc'
        · simp
        · exact False.elim ((not_le_of_gt ((List.pairwise_cons.mp hcases.2.1).1 _ hc')) ht.2)
    · intro ht
      rcases List.mem_append.mp ht with h | h
      · have hro := (mem_openedOrder roster clock final t).mp
          (hd.symm ▸ List.mem_append_left _ h)
        exact ⟨hro.1, le_of_lt (hcases.2.2 _ h _ (by simp))⟩
      · have hh : t = u := by simpa using h
        subst t
        exact ⟨hu.1, le_rfl⟩
  exact sorted_clock_unique clock hm (openedOrder_sorted hr clock hc _) hlast


/-- A cutoff identified by the kth acceptance on the ordinary path gives
    exactly the original true kth-step survival event. -/
theorem seeds_acceptedIndex_at_ordinary_cut
    (target : List Edge) (g : Graph) (hg : g.Nodup) (hi : ∀ e ∈ target, e ∈ g)
    (roster : List Offer) (hr : roster.Nodup) (clock : Offer → ℝ)
    (hc : Set.InjOn clock {t | t ∈ roster}) (s final : ℝ) (hsf : s ≤ final)
    (u : Offer) (hur : u ∈ roster) (hu : touches target u = false) (hus : clock u = s)
    (ordinary : List Offer) (hno : ordinary.Nodup)
    (hso : ordinary.Pairwise (fun a b => clock a < clock b))
    (hord : ∀ t, t ∈ ordinary ↔ t ∈ roster ∧ clock t ≤ s ∧ touches target t = false)
    (k : ℕ) (hk : (scan g (beforeClock clock ordinary s)).2.length + 1 = k)
    (hlive : Eligible (scan g (beforeClock clock ordinary s)).1 u) :
    (∀ e ∈ target, e ∈ acceptedIndexedGraph g (openedOrder roster clock final) k) ↔
      ∀ e ∈ target, e ∈ (scan g (openedOrder roster clock s)).1 := by
  have huf : u ∈ openedOrder roster clock final :=
    (mem_openedOrder _ _ _ _).mpr ⟨hur, hus ▸ hsf⟩
  obtain ⟨past, rest, hd⟩ := List.mem_iff_append.mp huf
  have hcut := openedOrder_eq_past_last hr clock hc final past u rest hd
  rw [hus] at hcut
  have hbefore := beforeProtected_eq target clock roster (openedOrder roster clock s) ordinary
    (openedOrder_nodup hr _ _) hno (openedOrder_sorted hr clock hc s) hso s
    (mem_openedOrder _ _ _) hord past u [] hcut
  rw [hus] at hbefore
  have hl : Eligible (ordinaryPrefixGraph target g past) u := by
    unfold ordinaryPrefixGraph
    rw [hbefore]
    exact hlive
  rw [hd, hcut, ← hk, ← hbefore]
  exact (target_at_ordinary_stop_iff target g hg hi past u rest hu
    hl).trans (target_survives_iff_protectedSafe target g hg hi _).symm


/-- The exact true accepted-index survival likelihood, when the ordinary
    array has a kth acceptance before the full horizon. The time of that
    ordinary acceptance may depend on all fixed ordinary clock values,
    and no concentration-based stopping-time substitution is needed. -/
theorem acceptedIndex_seed_atomless_likelihood {J : Type*} [Fintype J]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (target : List Edge) (g : Graph) (hg : g.Nodup) (hinit : ∀ e ∈ target, e ∈ g)
    (roster : List Offer) (hr : roster.Nodup) (fixed : Offer → ℝ)
    (label : J → Offer) (hl : Function.Injective label)
    (hprot : ∀ t, (t ∈ roster ∧ touches target t = true) ↔ ∃ j, label j = t)
    (hfixed : Set.InjOn fixed {t | t ∈ roster ∧ touches target t = false})
    (final : ℝ) (u : Offer) (hur : u ∈ roster) (hu : touches target u = false)
    (huf : fixed u ≤ final) (k : ℕ)
    (hk : let ordinary := openedOrder (roster.filter fun t => !touches target t) fixed (fixed u)
      (scan g (beforeClock fixed ordinary (fixed u))).2.length + 1 = k)
    (hlive : let ordinary := openedOrder (roster.filter fun t => !touches target t) fixed (fixed u)
      Eligible (scan g (beforeClock fixed ordinary (fixed u))).1 u) :
    let ordinary := openedOrder (roster.filter fun t => !touches target t) fixed (fixed u)
    clockMeasure μ {x : J → ℝ | ∀ e ∈ target, e ∈
      acceptedIndexedGraph g (openedOrder roster (assembleProtected fixed label x) final) k} =
      ∏ j, μ (safeClockSet g fixed ordinary (fixed u) (label j)) := by
  dsimp only
  rw [← early_seed_atomless_likelihood μ target g hg hinit roster hr fixed
    (fixed u) label hl hprot hfixed]
  apply measure_congr
  filter_upwards [ae_assembleProtected_no_ties μ roster target fixed label hl hprot hfixed]
    with x hx
  let ordinary := openedOrder (roster.filter fun t => !touches target t) fixed (fixed u)
  let a := assembleProtected fixed label x
  have hfx (t : Offer) (ht : touches target t = false) : a t = fixed t := by
    apply assembleProtected_ordinary
    intro hh
    have hbad := ((hprot t).mpr hh).2
    simp [ht] at hbad
  have hord (t : Offer) :
      t ∈ ordinary ↔ t ∈ roster ∧ a t ≤ fixed u ∧ touches target t = false := by
    by_cases h : touches target t = false
    · simp [ordinary, mem_openedOrder, h, hfx t h]
    · simp [ordinary, mem_openedOrder, h]
  have hnodup := hr.filter (fun t => !touches target t)
  have hi : Set.InjOn fixed {t | t ∈ roster.filter (fun t => !touches target t)} := by
    intro t ht v hv he
    simp only [Set.mem_ofPred_eq, List.mem_filter, Bool.not_eq_true'] at ht hv
    exact hfixed ht hv he
  have hso : ordinary.Pairwise (fun t v => a t < a v) :=
    (openedOrder_sorted hnodup fixed hi (fixed u)).imp_of_mem fun ht hv h => by
      rwa [hfx _ ((hord _).mp ht).2.2, hfx _ ((hord _).mp hv).2.2]
  have hb : beforeClock a ordinary (fixed u) = beforeClock fixed ordinary (fixed u) := by
    apply List.filter_congr
    intro t ht
    rw [hfx _ ((hord _).mp ht).2.2]

  exact seeds_acceptedIndex_at_ordinary_cut target g hg hinit roster hr a hx
    (fixed u) final huf u hur hu (hfx u hu) ordinary (openedOrder_nodup hnodup _ _) hso hord k
    (hb.symm ▸ hk) (hb.symm ▸ hlive)


/-- On protected success the true scan agrees with the ordinary-only scan,
    including the accepted count. -/
theorem protectedSafe_scan_eq (target : List Edge) (g : Graph) (order : List Offer)
    (h : protectedSafe target g order) :
    scan g order = scan g (order.filter fun t => !touches target t) := by
  induction order generalizing g with
  | nil => rfl
  | cons t ts ih =>
    by_cases ht : touches target t = true
    · have hn : ¬Eligible g t ∧ protectedSafe target g ts := by
        simpa [protectedSafe, ht] using h
      simpa [List.filter_cons, ht, scan, hn.1] using ih g hn.2
    · by_cases he : Eligible g t
      · have hh : protectedSafe target (removeOffer g t) ts := by
          simpa [protectedSafe, ht, he] using h
        simp [ht, scan, he, ih _ hh]
      · have hh : protectedSafe target g ts := by simpa [protectedSafe, ht, he] using h
        simpa [List.filter_cons, ht, scan, he] using ih g hh

/-- If the true kth acceptance exists and all target edges survive it, the
    ordinary-only scan must also reach k. Consequently an insufficient
    ordinary roster contributes exactly zero to the reached-and-survives
    event; an indexed terminal fallback alone would not justify that. -/
theorem ordinary_reaches_of_true_survival (target : List Edge) (g : Graph)
    (hg : g.Nodup) (order : List Offer) (k : ℕ)
    (hreach : k ≤ (scan g order).2.length)
    (hs : ∀ e ∈ target, e ∈ acceptedIndexedGraph g order k) :
    k ≤ (scan g (order.filter fun t => !touches target t)).2.length := by
  induction order generalizing g k with
  | nil =>
    have hk : k = 0 := by simpa [scan] using hreach
    simp [hk]
  | cons t ts ih =>
    cases k with
    | zero => simp
    | succ k =>
      by_cases he : Eligible g t
      · by_cases ht : touches target t = true
        · obtain ⟨e, het, heF⟩ := touches_iff.mp ht
          have hh := hs e heF
          simp only [acceptedIndexedGraph, scan, ite_eq_left he, List.take_succ_cons, replay] at hh
          exact False.elim (not_mem_remove_of_touched hg het (replay_mem_mono _ _ hh))
        · have hreach' : k ≤ (scan (removeOffer g t) ts).2.length := by
            simpa [scan, he] using hreach
          have hs' : ∀ e ∈ target, e ∈ acceptedIndexedGraph (removeOffer g t) ts k := by
            simpa [acceptedIndexedGraph, scan, he, List.take_succ_cons, replay] using hs
          simpa [List.filter_cons, ht, scan, he] using
            ih (removeOffer g t) (remove_nodup hg t) k hreach' hs'
      · have hreach' : k + 1 ≤ (scan g ts).2.length := by simpa [scan, he] using hreach
        have hs' : ∀ e ∈ target, e ∈ acceptedIndexedGraph g ts (k+1) := by
          simpa [acceptedIndexedGraph, scan, he] using hs
        have hh := ih g hg (k+1) hreach' hs'
        cases ht : touches target t <;> simpa [List.filter_cons, ht, scan, he] using hh

end AcceptedIndex
end JSP960.RemovalTerminalLaw

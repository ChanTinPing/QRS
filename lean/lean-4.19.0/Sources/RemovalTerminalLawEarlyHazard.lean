import RemovalTerminalLawEarly
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The actual thin-prefix protected hazard and its target wedge multiplicity. -/
namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable local instance : DecidableEq Offer := Classical.decEq Offer

noncomputable def offerEdges (t : Offer) : Finset Edge := t.edges.toFinset

noncomputable def targetMultiplicity (F : Finset Edge) (t : Offer) : ℕ :=
  (offerEdges t ∩ F).card

theorem mem_offerEdges (t : Offer) (e : Edge) : e ∈ offerEdges t ↔ e ∈ t.edges :=
  List.mem_toFinset

theorem card_offerEdges (t : Offer) : (offerEdges t).card = 3 := by
  obtain ⟨a,b,c,hab,hbc⟩ := t
  have hac : a < c := hab.trans hbc
  simp [offerEdges, Offer.edges, ne_of_lt hab, ne_of_lt hbc, ne_of_lt hac, ne_of_gt hab, ne_of_gt hbc, ne_of_gt hac]

theorem targetMultiplicity_le_two (F : Finset Edge)
    (hF : ∀ t, ¬offerEdges t ⊆ F) (t : Offer) : targetMultiplicity F t ≤ 2 := by
  classical
  have hss : offerEdges t ∩ F ⊂ offerEdges t := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.inter_subset_left, ?_⟩
    intro h
    apply hF t
    exact h ▸ Finset.inter_subset_right
  have h := Finset.card_lt_card hss
  rw [card_offerEdges] at h
  exact (Nat.lt_succ_iff.mp h)

theorem touches_iff_multiplicity (F : Finset Edge) (t : Offer) :
    touches F.toList t = true ↔ 0 < targetMultiplicity F t := by
  classical
  rw [touches_iff, targetMultiplicity, Finset.card_pos]
  simp only [Finset.mem_toList, Finset.Nonempty, Finset.mem_inter, mem_offerEdges]

section Sum


/-- A weighted wedge count, indexed first by seed edge. Each triangle
    contributes with the number of its protected edges. -/
theorem seed_weighted_wedge_sum (F : Finset Edge) (T : Finset Offer) (q : Offer → ℝ) :
    (∑ e ∈ F, ∑ t ∈ T.filter (fun t => e ∈ offerEdges t), q t) =
      ∑ t ∈ T, (targetMultiplicity F t : ℝ) * q t := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hset : F.filter (fun e => e ∈ offerEdges t) = offerEdges t ∩ F := by
    ext e
    simp [and_comm]
  rw [hset, targetMultiplicity]

/-- For triangle-free seeds, the only overcharge in the wedge sum is the
    hazard of each two-seed triangle, charged exactly once. -/
theorem triangleFree_hazard_decomposition (F : Finset Edge)
    (hF : ∀ t, ¬offerEdges t ⊆ F) (T : Finset Offer) (q : Offer → ℝ) :
    (∑ e ∈ F, ∑ t ∈ T.filter (fun t => e ∈ offerEdges t), q t) =
      (∑ t ∈ T.filter (fun t => touches F.toList t = true), q t) +
        (∑ t ∈ T.filter (fun t => targetMultiplicity F t = 2), q t) := by
  classical
  rw [seed_weighted_wedge_sum]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib, touches_iff_multiplicity]
  apply Finset.sum_congr rfl
  intro t ht
  have hm := targetMultiplicity_le_two F hF t
  have hp : targetMultiplicity F t = 0 ∨ targetMultiplicity F t = 1 ∨
      targetMultiplicity F t = 2 := by omega
  rcases hp with h | h | h <;> norm_num [h, two_mul]

end Sum

section Integration

/-- The live candidate at a clock value is computed on the actual ordinary
    suppressed scan, not a fresh independent host or terminal proxy. -/
def activeHazardSet (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer)
    (s : ℝ) (t : Offer) : Set ℝ :=
  {a | a ≤ s ∧ Eligible (scan g (beforeClock clock ordinary a)).1 t}

theorem measurable_activeHazardSet (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer)
    (s : ℝ) (t : Offer) : MeasurableSet (activeHazardSet g clock ordinary s t) :=
  measurableSet_Iic.inter (measurable_beforeClock_test clock ordinary fun xs =>
    Eligible (scan g xs).1 t)

noncomputable def activeBit (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer)
    (s : ℝ) (t : Offer) : ℝ → ℝ :=
  (activeHazardSet g clock ordinary s t).indicator (fun _ => 1)

theorem integrable_activeBit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer) (s : ℝ) (t : Offer) :
    Integrable (activeBit g clock ordinary s t) μ :=
  (integrable_const 1).indicator (measurable_activeHazardSet g clock ordinary s t)

theorem protectedHazard_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer) (s : ℝ) (t : Offer) :
    protectedHazard μ g clock ordinary s t =
      ∫ a, activeBit g clock ordinary s t a ∂μ := by
  rw [activeBit, integral_indicator (measurable_activeHazardSet g clock ordinary s t),
    integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    smul_eq_mul, mul_one]
  rfl

/-- Each time slice counts actual live completing triangles around every
    protected edge. For a full triangle roster these are its common neighbors. -/
noncomputable def liveSeedWedges (F : Finset Edge) (T : Finset Offer)
    (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer) (s a : ℝ) : ℝ :=
  ∑ e ∈ F, ∑ t ∈ T.filter (fun t => e ∈ offerEdges t), activeBit g clock ordinary s t a

noncomputable def liveDoubleCharge (F : Finset Edge) (T : Finset Offer)
    (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer) (s a : ℝ) : ℝ :=
  ∑ t ∈ T.filter (fun t => targetMultiplicity F t = 2), activeBit g clock ordinary s t a

/-- Exact hazard sum equals integrated common-neighbor wedge count less the
    integrated live two-target triangles. Exposure up to the accepted-index
    time is inserted by the caller supplying that ordinary stopping time. -/
theorem protectedHazard_wedge_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : Finset Edge) (hF : ∀ t, ¬offerEdges t ⊆ F) (T : Finset Offer)
    (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer) (s : ℝ) :
    (∑ t ∈ T.filter (fun t => touches F.toList t = true),
      protectedHazard μ g clock ordinary s t) =
      (∫ a, liveSeedWedges F T g clock ordinary s a ∂μ) -
      (∫ a, liveDoubleCharge F T g clock ordinary s a ∂μ) := by
  unfold liveSeedWedges liveDoubleCharge
  rw [integral_finset_sum, integral_finset_sum]
  · have hw (e : Edge) : (∫ a, ∑ t ∈ T.filter (fun t => e ∈ offerEdges t),
          activeBit g clock ordinary s t a ∂μ) =
        ∑ t ∈ T.filter (fun t => e ∈ offerEdges t), protectedHazard μ g clock ordinary s t := by
      rw [integral_finset_sum]
      · simp only [protectedHazard_integral]
      · exact fun t _ => integrable_activeBit μ g clock ordinary s t
    simp_rw [hw, ← protectedHazard_integral]
    rw [triangleFree_hazard_decomposition F hF, add_sub_cancel_right]
  · exact fun t _ => integrable_activeBit μ g clock ordinary s t
  · intro e _
    exact integrable_finset_sum _ fun t _ => integrable_activeBit μ g clock ordinary s t

end Integration

section Book

/-- Canonical undirected edge. -/
def canonicalEdge (a b : ℕ) : Edge := (min a b, max a b)

/-- The two-anchor book seed, with no ordered-label convention on tips. -/
def bookSeed (a b : ℕ) (tips : Finset ℕ) : Finset Edge :=
  (({a,b} : Finset ℕ) ×ˢ tips).image (fun p => canonicalEdge p.1 p.2)

theorem mem_bookSeed_iff {a b x y : ℕ} (tips : Finset ℕ) (hxy : x < y) :
    (x,y) ∈ bookSeed a b tips ↔
      (x ∈ ({a,b} : Finset ℕ) ∧ y ∈ tips) ∨
      (y ∈ ({a,b} : Finset ℕ) ∧ x ∈ tips) := by
  rw [bookSeed, Finset.mem_image]
  constructor
  · rintro ⟨⟨p,q⟩, hpq, he⟩
    rw [Finset.mem_product] at hpq
    by_cases hp : p ≤ q
    · simp [canonicalEdge, min_eq_left hp, max_eq_right hp] at he
      exact Or.inl ⟨he.1 ▸ hpq.1, he.2 ▸ hpq.2⟩
    · have hq := le_of_not_ge hp
      simp [canonicalEdge, min_eq_right hq, max_eq_left hq] at he
      exact Or.inr ⟨he.2 ▸ hpq.1, he.1 ▸ hpq.2⟩
  · rintro (⟨hx,hy⟩|⟨hy,hx⟩)
    · exact ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, by simp [canonicalEdge, hxy.le]⟩
    · exact ⟨(y,x), Finset.mem_product.mpr ⟨hy,hx⟩,
        by simp [canonicalEdge, min_eq_right hxy.le, max_eq_left hxy.le]⟩

def anchorPage (anchors tips : Finset ℕ) (t : Offer) : Prop :=
  (t.a ∈ anchors ∧ t.b ∈ anchors ∧ t.c ∈ tips) ∨
  (t.a ∈ anchors ∧ t.c ∈ anchors ∧ t.b ∈ tips) ∨
  (t.b ∈ anchors ∧ t.c ∈ anchors ∧ t.a ∈ tips)

def tipPage (anchors tips : Finset ℕ) (t : Offer) : Prop :=
  (t.a ∈ tips ∧ t.b ∈ tips ∧ t.c ∈ anchors) ∨
  (t.a ∈ tips ∧ t.c ∈ tips ∧ t.b ∈ anchors) ∨
  (t.b ∈ tips ∧ t.c ∈ tips ∧ t.a ∈ anchors)

private theorem targetMultiplicity_formula (F : Finset Edge) (t : Offer) :
    targetMultiplicity F t = (if (t.a,t.b) ∈ F then 1 else 0) +
      (if (t.b,t.c) ∈ F then 1 else 0) + (if (t.a,t.c) ∈ F then 1 else 0) := by
  have hab := ne_of_lt t.ab
  have hac := ne_of_lt (t.ab.trans t.bc)
  have hbc := ne_of_lt t.bc
  unfold targetMultiplicity offerEdges
  simp only [Offer.edges, List.toFinset_cons, List.toFinset_nil,
    ← Finset.filter_mem_eq_inter]
  have h₁ : (t.a,t.b) ∉ ({(t.b,t.c),(t.a,t.c)} : Finset Edge) := by simp [hab, hbc]
  have h₂ : (t.b,t.c) ∉ ({(t.a,t.c)} : Finset Edge) := by simp [Ne.symm hab]
  by_cases hAB : (t.a,t.b) ∈ F <;>
    by_cases hBC : (t.b,t.c) ∈ F <;>
    by_cases hAC : (t.a,t.c) ∈ F <;>
    simp [Finset.filter_insert, Finset.card_insert_of_not_mem, Finset.filter_singleton, h₁, h₂, hAB, hBC, hAC,
      hab, hac, hbc, Ne.symm hab, Ne.symm hbc]

/-- A two-seed triangle is either a book page with hidden anchor chord,
    or a page completed by the edge between two tips. -/
theorem book_double_iff (a b : ℕ) (tips : Finset ℕ)
    (ha : a ∉ tips) (hb : b ∉ tips) (t : Offer) :
    targetMultiplicity (bookSeed a b tips) t = 2 ↔
      anchorPage {a,b} tips t ∨ tipPage {a,b} tips t := by
  simp only [targetMultiplicity_formula, mem_bookSeed_iff tips t.ab,
    mem_bookSeed_iff tips t.bc, mem_bookSeed_iff tips (t.ab.trans t.bc)]
  have hdis (v : ℕ) (h : v ∈ ({a,b} : Finset ℕ)) : v ∉ tips := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> assumption
  unfold anchorPage tipPage
  by_cases hA : t.a ∈ ({a,b} : Finset ℕ) <;>
    by_cases hB : t.b ∈ ({a,b} : Finset ℕ) <;>
    by_cases hC : t.c ∈ ({a,b} : Finset ℕ) <;>
    by_cases hAt : t.a ∈ tips <;> by_cases hBt : t.b ∈ tips <;> by_cases hCt : t.c ∈ tips <;>
    simp_all only [hA, hB, hC, hAt, hBt, hCt, and_true, and_false, true_and, false_and,
      or_true, or_false, true_or, false_or, if_true, if_false, Nat.reduceAdd, Nat.reduceEqDiff,
      iff_true, iff_false, not_false_eq_true, hdis]


private theorem anchorChord {a b x y : ℕ} (hxy : x < y)
    (hx : x ∈ ({a,b} : Finset ℕ)) (hy : y ∈ ({a,b} : Finset ℕ)) :
    (x,y) = canonicalEdge a b := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · omega
  · simp [canonicalEdge, hxy.le]
  · simp [canonicalEdge, min_eq_right hxy.le, max_eq_left hxy.le]
  · omega

theorem anchorPage_live_iff (a b : ℕ) (tips : Finset ℕ) (g : Graph) (t : Offer)
    (hpage : anchorPage {a,b} tips t)
    (hseed : ∀ e ∈ bookSeed a b tips, e ∈ g) :
    Eligible g t ↔ canonicalEdge a b ∈ g := by
  have hs (x y : ℕ) (hxy : x < y)
      (h : (x ∈ ({a,b} : Finset ℕ) ∧ y ∈ tips) ∨
        (y ∈ ({a,b} : Finset ℕ) ∧ x ∈ tips)) : (x,y) ∈ g :=
    hseed _ ((mem_bookSeed_iff tips hxy).mpr h)
  change ((t.a,t.b) ∈ g ∧ (t.b,t.c) ∈ g ∧ (t.a,t.c) ∈ g) ↔ _
  rcases hpage with ⟨hA,hB,hC⟩ | ⟨hA,hC,hB⟩ | ⟨hB,hC,hA⟩
  · rw [anchorChord t.ab hA hB]
    simp [hs _ _ t.bc (Or.inl ⟨hB,hC⟩), hs _ _ (t.ab.trans t.bc) (Or.inl ⟨hA,hC⟩)]
  · rw [anchorChord (t.ab.trans t.bc) hA hC]
    simp [hs _ _ t.ab (Or.inl ⟨hA,hB⟩), hs _ _ t.bc (Or.inr ⟨hC,hB⟩)]
  · rw [anchorChord t.bc hB hC]
    simp [hs _ _ t.ab (Or.inr ⟨hB,hA⟩), hs _ _ (t.ab.trans t.bc) (Or.inr ⟨hC,hA⟩)]

def tipChord (tips : Finset ℕ) (t : Offer) : Edge :=
  if t.a ∈ tips ∧ t.b ∈ tips then (t.a,t.b)
  else if t.b ∈ tips ∧ t.c ∈ tips then (t.b,t.c) else (t.a,t.c)

theorem tipPage_live_iff (a b : ℕ) (tips : Finset ℕ) (ha : a ∉ tips) (hb : b ∉ tips)
    (g : Graph) (t : Offer) (hpage : tipPage {a,b} tips t)
    (hseed : ∀ e ∈ bookSeed a b tips, e ∈ g) :
    Eligible g t ↔ tipChord tips t ∈ g := by
  have hs (x y : ℕ) (hxy : x < y)
      (h : (x ∈ ({a,b} : Finset ℕ) ∧ y ∈ tips) ∨
        (y ∈ ({a,b} : Finset ℕ) ∧ x ∈ tips)) : (x,y) ∈ g :=
    hseed _ ((mem_bookSeed_iff tips hxy).mpr h)
  have hnot (v : ℕ) (hv : v ∈ ({a,b} : Finset ℕ)) : v ∉ tips := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  change ((t.a,t.b) ∈ g ∧ (t.b,t.c) ∈ g ∧ (t.a,t.c) ∈ g) ↔ _
  rcases hpage with ⟨hA,hB,hC⟩ | ⟨hA,hC,hB⟩ | ⟨hB,hC,hA⟩
  · simp [tipChord, hA, hB, hs _ _ t.bc (Or.inr ⟨hC,hB⟩),
      hs _ _ (t.ab.trans t.bc) (Or.inr ⟨hC,hA⟩)]
  · simp [tipChord, hnot _ hB, hs _ _ t.ab (Or.inr ⟨hB,hA⟩),
      hs _ _ t.bc (Or.inl ⟨hB,hC⟩)]
  · simp [tipChord, hnot _ hA, hB, hC, hs _ _ t.ab (Or.inl ⟨hA,hB⟩),
      hs _ _ (t.ab.trans t.bc) (Or.inl ⟨hA,hC⟩)]

theorem ordinary_book_edges_retained (a b : ℕ) (tips : Finset ℕ)
    (g : Graph) (hg : g.Nodup)
    (hseed : ∀ e ∈ bookSeed a b tips, e ∈ g)
    (clock : Offer → ℝ) (ordinary : List Offer)
    (hord : ∀ t ∈ ordinary, touches (bookSeed a b tips).toList t = false) (z : ℝ) :
    ∀ e ∈ bookSeed a b tips, e ∈ (scan g (beforeClock clock ordinary z)).1 := by
  intro e he
  apply target_survives_if_no_touches (bookSeed a b tips).toList g hg
  · simpa only [Finset.mem_toList] using hseed
  · intro t ht
    exact hord t (List.mem_of_mem_filter ht)
  · exact Finset.mem_toList.mpr he


/-- A book seed contains no full triangle. -/
theorem bookSeed_triangleFree (a b : ℕ) (tips : Finset ℕ) (ha : a ∉ tips) (hb : b ∉ tips)
    (t : Offer) : ¬ offerEdges t ⊆ bookSeed a b tips := by
  intro h
  have hab := (mem_bookSeed_iff tips t.ab).mp (h ((mem_offerEdges t _).mpr (by simp [Offer.edges])))
  have hbc := (mem_bookSeed_iff tips t.bc).mp (h ((mem_offerEdges t _).mpr (by simp [Offer.edges])))
  have hac := (mem_bookSeed_iff tips (t.ab.trans t.bc)).mp
    (h ((mem_offerEdges t _).mpr (by simp [Offer.edges])))
  have hn (v : ℕ) (hv : v ∈ ({a,b} : Finset ℕ)) : v ∉ tips := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have h1 := hn t.a
  have h2 := hn t.b
  have h3 := hn t.c
  tauto

noncomputable def anchorPages (a b : ℕ) (tips : Finset ℕ) (T : Finset Offer) : Finset Offer := by
  classical
  exact T.filter (anchorPage {a,b} tips)

noncomputable def tipPages (a b : ℕ) (tips : Finset ℕ) (T : Finset Offer) : Finset Offer := by
  classical
  exact T.filter (tipPage {a,b} tips)

/-- Actual time-slice double-charge correction: all hidden-anchor pages
    fluctuate together, and the tip-wedge pages are charged according
    to their own third edges. -/
theorem book_doubleCharge_chords (a b : ℕ) (tips : Finset ℕ)
    (ha : a ∉ tips) (hb : b ∉ tips) (T : Finset Offer)
    (g : Graph) (hg : g.Nodup) (hseed : ∀ e ∈ bookSeed a b tips, e ∈ g)
    (clock : Offer → ℝ) (ordinary : List Offer)
    (hord : ∀ t ∈ ordinary, touches (bookSeed a b tips).toList t = false)
    (s z : ℝ) :
    liveDoubleCharge (bookSeed a b tips) T g clock ordinary s z =
      ((anchorPages a b tips T).card : ℝ) *
        (if z ≤ s ∧ canonicalEdge a b ∈ (scan g (beforeClock clock ordinary z)).1 then 1 else 0) +
      ∑ t ∈ tipPages a b tips T,
        (if z ≤ s ∧ tipChord tips t ∈ (scan g (beforeClock clock ordinary z)).1 then 1 else 0) := by
  classical
  have hs := ordinary_book_edges_retained a b tips g hg hseed clock ordinary hord z
  have hd (t : Offer) : ¬(anchorPage {a,b} tips t ∧ tipPage {a,b} tips t) := by
    have hn (v : ℕ) (hv : v ∈ ({a,b} : Finset ℕ)) : v ∉ tips := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    have h1 := hn t.a
    have h2 := hn t.b
    have h3 := hn t.c
    unfold anchorPage tipPage
    tauto
  have hp (t : Offer) (h : anchorPage {a,b} tips t) :
      activeBit g clock ordinary s t z =
        (if z ≤ s ∧ canonicalEdge a b ∈ (scan g (beforeClock clock ordinary z)).1 then 1 else 0) := by
    unfold activeBit
    simp only [indicator_apply, activeHazardSet, Set.mem_setOf_eq]
    simp [anchorPage_live_iff a b tips _ t h hs]
  have ht (t : Offer) (h : tipPage {a,b} tips t) :
      activeBit g clock ordinary s t z =
        (if z ≤ s ∧ tipChord tips t ∈ (scan g (beforeClock clock ordinary z)).1 then 1 else 0) := by
    unfold activeBit
    simp only [indicator_apply, activeHazardSet, Set.mem_setOf_eq]
    simp [tipPage_live_iff a b tips ha hb _ t h hs]
  have hc : ((anchorPages a b tips T).card : ℝ) *
        (if z ≤ s ∧ canonicalEdge a b ∈ (scan g (beforeClock clock ordinary z)).1 then 1 else 0) =
      ∑ _ ∈ anchorPages a b tips T,
        (if z ≤ s ∧ canonicalEdge a b ∈ (scan g (beforeClock clock ordinary z)).1 then 1 else 0) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hc]
  simp only [liveDoubleCharge, anchorPages, tipPages, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h1 : anchorPage {a,b} tips t
  · have h2 : ¬tipPage {a,b} tips t := fun h => hd t ⟨h1,h⟩
    simp [h1, h2, book_double_iff a b tips ha hb, hp t h1]
  by_cases h2 : tipPage {a,b} tips t
  · simp [h1, h2, book_double_iff a b tips ha hb, ht t h2]
  · simp [h1, h2, book_double_iff a b tips ha hb]

private def vertexFinset (t : Offer) : Finset ℕ := {t.a,t.b,t.c}

private theorem offer_eq_of_vertices {u v : Offer} (h : vertexFinset u = vertexFinset v) : u = v := by
  have hnd (t : Offer) : ([t.a,t.b,t.c] : List ℕ).Nodup := by
    simp [ne_of_lt t.ab, ne_of_lt t.bc, ne_of_lt (t.ab.trans t.bc)]
  have hsorted (t : Offer) : ([t.a,t.b,t.c] : List ℕ).Pairwise (· ≤ ·) := by
    simp [t.ab.le, t.bc.le, (t.ab.trans t.bc).le]
  have he := List.eq_of_perm_of_sorted
    ((List.perm_ext_iff_of_nodup (hnd u) (hnd v)).mpr fun i => by
      have hi := congrArg (fun s : Finset ℕ => i ∈ s) h
      simpa [vertexFinset] using iff_of_eq hi)
    (hsorted u) (hsorted v)
  obtain ⟨a,b,c,hab,hbc⟩ := u
  obtain ⟨x,y,z,hxy,hyz⟩ := v
  simp only [List.cons.injEq] at he
  obtain ⟨rfl,rfl,rfl,_⟩ := he
  rfl


private def endpoints (E : Finset Edge) : Finset ℕ :=
  E.biUnion fun e => {e.1,e.2}

private theorem endpoints_two_targets (F : Finset Edge) (t : Offer)
    (ht : targetMultiplicity F t = 2) :
    endpoints (offerEdges t ∩ F) = vertexFinset t := by
  rw [targetMultiplicity_formula] at ht
  ext i
  simp only [endpoints, vertexFinset, Finset.mem_biUnion, Finset.mem_inter,
    mem_offerEdges, Offer.edges, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
  by_cases hAB : (t.a,t.b) ∈ F <;> by_cases hBC : (t.b,t.c) ∈ F <;>
    by_cases hAC : (t.a,t.c) ∈ F <;>
    norm_num [hAB, hBC, hAC] at ht
  all_goals
    constructor
    · rintro ⟨e, ⟨he, _⟩, hi⟩
      rcases he with rfl | rfl | rfl <;> tauto
    · intro h
      rcases h with rfl | rfl | rfl
      all_goals
        first
        | exact ⟨_, ⟨Or.inl rfl, hAB⟩, Or.inl rfl⟩
        | exact ⟨_, ⟨Or.inl rfl, hAB⟩, Or.inr rfl⟩
        | exact ⟨_, ⟨Or.inr (Or.inl rfl), hBC⟩, Or.inl rfl⟩
        | exact ⟨_, ⟨Or.inr (Or.inl rfl), hBC⟩, Or.inr rfl⟩
        | exact ⟨_, ⟨Or.inr (Or.inr rfl), hAC⟩, Or.inl rfl⟩
        | exact ⟨_, ⟨Or.inr (Or.inr rfl), hAC⟩, Or.inr rfl⟩

/-- A pair of distinct protected triangle edges identifies all three
    vertices. Hence the correction never counts more than choose(|F|,2)
    triangles, regardless of the ordinary path. -/
theorem doubleCharge_card_le (F : Finset Edge) (T : Finset Offer) :
    (T.filter (fun t => targetMultiplicity F t = 2)).card ≤ F.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 F]
  refine Finset.card_le_card_of_injOn (fun t => offerEdges t ∩ F) ?_ ?_
  · intro t ht
    exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, (Finset.mem_filter.mp ht).2⟩
  · intro t ht u hu h
    have h1 := endpoints_two_targets F t (Finset.mem_filter.mp ht).2
    have h2 := endpoints_two_targets F u (Finset.mem_filter.mp hu).2
    change offerEdges t ∩ F = offerEdges u ∩ F at h
    rw [h, h2] at h1
    exact offer_eq_of_vertices h1.symm

theorem bookSeed_card_le (a b : ℕ) (tips : Finset ℕ) :
    (bookSeed a b tips).card ≤ 2 * tips.card := by
  calc
    (bookSeed a b tips).card ≤ (({a,b} : Finset ℕ) ×ˢ tips).card := Finset.card_image_le
    _ = ({a,b} : Finset ℕ).card * tips.card := Finset.card_product _ _
    _ ≤ _ := Nat.mul_le_mul_right _ ((Finset.card_insert_le a {b}).trans (by simp))

end Book

section Quantitative

theorem protectedHazard_nonneg (μ : Measure ℝ)
    (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer) (s : ℝ) (t : Offer) :
    0 ≤ protectedHazard μ g clock ordinary s t := ENNReal.toReal_nonneg

theorem protectedHazard_le_cutoff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer) (s : ℝ) (t : Offer) :
    protectedHazard μ g clock ordinary s t ≤ (μ (Iic s)).toReal :=
  ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun _ h => h.1)

theorem liveDoubleCharge_integral_eq_sum (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : Finset Edge) (T : Finset Offer)
    (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer) (s : ℝ) :
    (∫ a, liveDoubleCharge F T g clock ordinary s a ∂μ) =
      ∑ t ∈ T.filter (fun t => targetMultiplicity F t = 2), protectedHazard μ g clock ordinary s t := by
  unfold liveDoubleCharge
  rw [integral_finset_sum]
  · simp only [protectedHazard_integral]
  · exact fun t _ => integrable_activeBit μ g clock ordinary s t

theorem liveDoubleCharge_budget (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : Finset Edge) (T : Finset Offer)
    (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer) (s : ℝ) :
    let D := ∫ a, liveDoubleCharge F T g clock ordinary s a ∂μ
    0 ≤ D ∧ D ≤ (F.card.choose 2 : ℝ) * (μ (Iic s)).toReal := by
  dsimp only
  rw [liveDoubleCharge_integral_eq_sum]
  constructor
  · exact Finset.sum_nonneg fun t _ => protectedHazard_nonneg μ g clock ordinary s t
  · calc
      _ ≤ ∑ _ ∈ T.filter (fun t => targetMultiplicity F t = 2), (μ (Iic s)).toReal :=
        Finset.sum_le_sum fun t _ => protectedHazard_le_cutoff μ g clock ordinary s t
      _ = _ * (μ (Iic s)).toReal := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast doubleCharge_card_le F T)
        ENNReal.toReal_nonneg

/-- Quantitative reduction at the actual ordinary prefix. Write `W` for
    its integrated wedge exposure and `b` for the one-clock CDF at the
    prefix time. The log survival likelihood differs from `−W` by at most
    a quadratic-hazard term `2 b W` and a duplicate-wedge term
    `choose(|F|,2) b`. No independent-edge law is used. -/
theorem protected_wedge_log_sandwich (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : Finset Edge) (hF : ∀ t, ¬offerEdges t ⊆ F) (T : Finset Offer)
    (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer) (s : ℝ)
    (hcut : (μ (Iic s)).toReal ≤ 1/2) :
    let W := ∫ a, liveSeedWedges F T g clock ordinary s a ∂μ;
    let P := ∏ t ∈ T.filter (fun t => touches F.toList t = true),
      (μ (safeClockSet g clock ordinary s t)).toReal;
    -W - 2 * (μ (Iic s)).toReal * W ≤ Real.log P ∧
      Real.log P ≤ -W + (F.card.choose 2 : ℝ) * (μ (Iic s)).toReal := by
  classical
  let R := T.filter (fun t => touches F.toList t = true)
  let q (t : Offer) := protectedHazard μ g clock ordinary s t
  let W := ∫ a, liveSeedWedges F T g clock ordinary s a ∂μ
  let D := ∫ a, liveDoubleCharge F T g clock ordinary s a ∂μ
  let b := (μ (Iic s)).toReal
  change -W - 2 * b * W ≤ Real.log (∏ t ∈ R, (μ (safeClockSet g clock ordinary s t)).toReal) ∧
    Real.log (∏ t ∈ R, (μ (safeClockSet g clock ordinary s t)).toReal) ≤
      -W + (F.card.choose 2 : ℝ) * b
  simp_rw [safeClockSet_toReal]
  have hq0 (t : Offer) : 0 ≤ q t := protectedHazard_nonneg _ _ _ _ _ _
  have hq1 (t : Offer) : q t ≤ b := protectedHazard_le_cutoff _ _ _ _ _ _
  have hhalf (t : R) : q t.val ≤ 1 / 2 := (hq1 _).trans hcut
  have hh : -(∑ t ∈ R, q t) - 2 * (∑ t ∈ R, q t ^ 2) ≤
      Real.log (∏ t ∈ R, (1 - q t)) ∧ Real.log (∏ t ∈ R, (1 - q t)) ≤ -(∑ t ∈ R, q t) := by
    simpa only [Finset.sum_coe_sort R q, Finset.sum_coe_sort R (fun t => q t ^ 2), Finset.prod_coe_sort R (fun t => 1 - q t)] using
      protected_log_product_sandwich (fun t : R => q t.val) hhalf
  have hwed : (∑ t ∈ R, q t) = W - D := protectedHazard_wedge_integral μ F hF T g clock ordinary s
  have hD : 0 ≤ D ∧ D ≤ (F.card.choose 2 : ℝ) * b :=
    liveDoubleCharge_budget μ F T g clock ordinary s
  have hsum : (∑ t ∈ R, q t ^ 2) ≤ b * W := by
    calc
      _ ≤ ∑ t ∈ R, b * q t := Finset.sum_le_sum fun t _ => by
        simpa [pow_two] using mul_le_mul_of_nonneg_right (hq1 t) (hq0 t)
      _ = b * (∑ t ∈ R, q t) := (Finset.mul_sum _ _ _).symm
      _ ≤ b * W := mul_le_mul_of_nonneg_left (by linarith [hD.1]) ENNReal.toReal_nonneg
  have h1 := hh.1
  have h2 := hh.2
  constructor <;> linarith [hD.1, hD.2]


/-- The actual accepted-index probability section, expressed as inequalities
    on its log likelihood from the ordinary wedge observable. -/
theorem acceptedIndex_true_wedge_log_sandwich {J : Type*} [Fintype J]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (F : Finset Edge) (hF : ∀ t, ¬offerEdges t ⊆ F)
    (g : Graph) (hg : g.Nodup) (hinit : ∀ e ∈ F.toList, e ∈ g)
    (roster : List Offer) (hr : roster.Nodup) (fixed : Offer → ℝ)
    (label : J → Offer) (hl : Function.Injective label)
    (hprot : ∀ t, (t ∈ roster ∧ touches F.toList t = true) ↔ ∃ j, label j = t)
    (hfixed : Set.InjOn fixed {t | t ∈ roster ∧ touches F.toList t = false})
    (final : ℝ) (u : Offer) (hur : u ∈ roster) (hu : touches F.toList u = false)
    (huf : fixed u ≤ final) (k : ℕ)
    (hk : let ordinary := openedOrder (roster.filter fun t => !touches F.toList t) fixed (fixed u)
      (scan g (beforeClock fixed ordinary (fixed u))).2.length + 1 = k)
    (hlive : let ordinary := openedOrder (roster.filter fun t => !touches F.toList t) fixed (fixed u)
      Eligible (scan g (beforeClock fixed ordinary (fixed u))).1 u)
    (hcut : (μ (Iic (fixed u))).toReal ≤ 1/2) :
    let ordinary := openedOrder (roster.filter fun t => !touches F.toList t) fixed (fixed u);
    let W := ∫ z, liveSeedWedges F roster.toFinset g fixed ordinary (fixed u) z ∂μ;
    let P := (PriorityClockLaw.clockMeasure μ {x : J → ℝ | ∀ e ∈ F.toList, e ∈
      acceptedIndexedGraph g (openedOrder roster (assembleProtected fixed label x) final) k}).toReal;
    -W - 2 * (μ (Iic (fixed u))).toReal * W ≤ Real.log P ∧
      Real.log P ≤ -W + (F.card.choose 2 : ℝ) * (μ (Iic (fixed u))).toReal := by
  classical
  dsimp only
  rw [acceptedIndex_seed_atomless_likelihood μ F.toList g hg hinit roster hr fixed label hl
    hprot hfixed final u hur hu huf k hk hlive, ENNReal.toReal_prod]
  let ordinary := openedOrder (roster.filter fun t => !touches F.toList t) fixed (fixed u)
  let Q (t : Offer) := (μ (safeClockSet g fixed ordinary (fixed u) t)).toReal
  have hprod : (∏ j : J, Q (label j)) = ∏ t ∈ roster.toFinset.filter
      (fun t => touches F.toList t = true), Q t := by
    refine Finset.prod_bij (fun j _ => label j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j _
      obtain ⟨hrj, htj⟩ := (hprot (label j)).mpr ⟨j, rfl⟩
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hrj, htj⟩
    · exact fun j _ l _ h => hl h
    · intro t ht
      obtain ⟨hm, hs⟩ := Finset.mem_filter.mp ht
      obtain ⟨j, hj⟩ := (hprot t).mp ⟨List.mem_toFinset.mp hm, hs⟩
      exact ⟨j, Finset.mem_univ _, hj⟩
  change _ ≤ Real.log (∏ j : J, Q (label j)) ∧ Real.log (∏ j : J, Q (label j)) ≤ _
  rw [hprod]
  exact protected_wedge_log_sandwich μ F hF roster.toFinset g fixed ordinary (fixed u) hcut

/-- Explicit relative error around the target reference `p^r`: a log
    exposure error plus the two deterministic finite corrections. -/
theorem relative_from_exposure {p P W b ε C : ℝ} {r : ℕ}
    (hp : 0 < p) (hP : 0 < P)
    (hmodel : |W + (r : ℝ) * Real.log p| ≤ ε)
    (hloglo : -W - 2 * b * W ≤ Real.log P)
    (hloghi : Real.log P ≤ -W + C * b) :
    p ^ r * Real.exp (-ε - 2 * b * W) ≤ P ∧
      P ≤ p ^ r * Real.exp (ε + C * b) := by
  have h1 := (abs_le.mp hmodel).1
  have h2 := (abs_le.mp hmodel).2
  have hlow : Real.log (p ^ r) + (-ε - 2 * b * W) ≤ Real.log P := by
    rw [Real.log_pow]
    linarith
  have hhigh : Real.log P ≤ Real.log (p ^ r) + (ε + C * b) := by
    rw [Real.log_pow]
    linarith
  constructor
  · have h := (Real.exp_le_exp.mpr hlow)
    simpa only [Real.exp_add, Real.exp_log (pow_pos hp _), Real.exp_log hP] using h
  · have h := (Real.exp_le_exp.mpr hhigh)
    simpa only [Real.exp_add, Real.exp_log (pow_pos hp _), Real.exp_log hP] using h


/-- Average conditional likelihoods without using unweighted failure
    probability as an error on a rare event. On the bad region use an
    integrable envelope (for the hazard law this can be the exponential
    of its upper log bound). The tail must be compared to the rare scale. -/
theorem average_relative_likelihood {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (G : Set Ω) (hG : MeasurableSet G)
    (P U : Ω → ℝ) (hP : Integrable P ρ) (hU : Integrable U ρ)
    (hn : ∀ ω, 0 ≤ P ω) (ref l h tail : ℝ)
    (hlo : ∀ ω ∈ G, ref * l ≤ P ω) (hhi : ∀ ω ∈ G, P ω ≤ ref * h)
    (hbad : ∀ ω ∈ Gᶜ, P ω ≤ U ω)
    (htail : (∫ ω in Gᶜ, U ω ∂ρ) ≤ ref * tail) :
    (ρ G).toReal * (ref * l) ≤ (∫ ω, P ω ∂ρ) ∧
      (∫ ω, P ω ∂ρ) ≤ (ρ G).toReal * (ref * h) + ref * tail := by
  have ha : ((ρ G).toReal * (ref * l)) ≤ ∫ ω in G, P ω ∂ρ := by
    rw [← smul_eq_mul, ← Measure.real, ← setIntegral_const]
    exact setIntegral_mono_on (integrable_const (ref * l)) hP.integrableOn hG hlo
  have hb : (∫ ω in G, P ω ∂ρ) ≤ (ρ G).toReal * (ref * h) := by
    rw [← smul_eq_mul, ← Measure.real, ← setIntegral_const]
    exact setIntegral_mono_on hP.integrableOn (integrable_const (ref * h)) hG hhi
  have hc : (∫ ω in Gᶜ, P ω ∂ρ) ≤ ref * tail :=
    (setIntegral_mono_on hP.integrableOn hU.integrableOn hG.compl hbad).trans htail
  have hd : 0 ≤ ∫ ω in Gᶜ, P ω ∂ρ := integral_nonneg hn
  have he := integral_add_compl hG hP
  constructor <;> linarith

end Quantitative

private def pageTip (tips : Finset ℕ) (t : Offer) : ℕ :=
  if t.a ∈ tips then t.a else if t.b ∈ tips then t.b else t.c

private theorem pageTip_vertices (a b : ℕ) (tips : Finset ℕ)
    (ha : a ∉ tips) (hb : b ∉ tips) (t : Offer) (h : anchorPage {a,b} tips t) :
    pageTip tips t ∈ tips ∧ vertexFinset t = insert (pageTip tips t) {a,b} := by
  have hnot (v : ℕ) (h : v ∈ ({a,b} : Finset ℕ)) : v ∉ tips := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> assumption
  have hp (x y : ℕ) (hxy : x < y) (hx : x ∈ ({a,b} : Finset ℕ))
      (hy : y ∈ ({a,b} : Finset ℕ)) : ({x,y} : Finset ℕ) = {a,b} := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · omega
    · rfl
    · ext i; simp [or_comm]
    · omega
  rcases h with ⟨hA,hB,hC⟩ | ⟨hA,hC,hB⟩ | ⟨hB,hC,hA⟩
  · simp only [pageTip, hnot _ hA, hnot _ hB, if_false]
    refine ⟨hC, ?_⟩
    rw [← hp _ _ t.ab hA hB]
    ext i
    simp [vertexFinset, or_left_comm, or_comm]
  · simp only [pageTip, hnot _ hA, hB, if_false, if_true]
    refine ⟨trivial, ?_⟩
    rw [← hp _ _ (t.ab.trans t.bc) hA hC]
    ext i
    simp [vertexFinset, or_left_comm, or_comm]
  · simp only [pageTip, hA, if_true]
    refine ⟨trivial, ?_⟩
    rw [← hp _ _ t.bc hB hC]
    rfl

/-- The common hidden-anchor contribution involves at most one page per
    tip. The time-slice bound thus scales as k, not k². -/
theorem anchorPages_card_le (a b : ℕ) (tips : Finset ℕ) (ha : a ∉ tips) (hb : b ∉ tips)
    (T : Finset Offer) : (anchorPages a b tips T).card ≤ tips.card := by
  classical
  refine Finset.card_le_card_of_injOn (pageTip tips) ?_ ?_
  · intro t ht
    exact (pageTip_vertices a b tips ha hb t (Finset.mem_filter.mp ht).2).1
  · intro t ht u hu h
    exact offer_eq_of_vertices ((pageTip_vertices a b tips ha hb t (Finset.mem_filter.mp ht).2).2.trans
      ((congrArg (fun i => insert i ({a,b} : Finset ℕ)) h).trans
        (pageTip_vertices a b tips ha hb u (Finset.mem_filter.mp hu).2).2.symm))

end JSP960.RemovalTerminalLaw

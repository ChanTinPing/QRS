module

public import RemovalTerminalLaw
public import RemovalTerminalLawReveal
public import Mathlib.Data.List.Sort
@[expose] public section

namespace JSP960.RemovalTerminalLaw

open TerminalInvariants RemovalProcess PriorityClockLaw CodegreeMomentAssembly
open MeasureTheory Set
open scoped ENNReal

/-- Scanning from the prefix remaining graph loses no information about the
    final graph or the accepted-deletion trajectory. -/
theorem scan_append (g : Graph) (early late : List Offer) :
    scan g (early ++ late) =
      let p := scan g early
      let q := scan p.1 late
      (q.1, p.2 ++ q.2) := by
  induction early generalizing g with
  | nil => simp [scan]
  | cons t ts ih =>
    by_cases ht : Eligible g t
    · simp [scan, ht, ih]
    · simp [scan, ht, ih]

variable {I : Type*}

def prefixOrder (read : I → Prop) {k : ℕ} (r : Fin k ≃ {i : I // read i}) : List I :=
  List.ofFn fun j => (r j).val

def suffixOrder (read : I → Prop) {n : ℕ} (r : Fin n ≃ {i : I // ¬read i}) : List I :=
  List.ofFn fun j => (r j).val

theorem mem_prefixOrder (read : I → Prop) {k : ℕ} (r : Fin k ≃ {i : I // read i}) (i : I) :
    i ∈ prefixOrder read r ↔ read i := by
  rw [prefixOrder, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    exact (r j).property
  · intro hi
    exact ⟨r.symm ⟨i, hi⟩, by simp⟩

theorem mem_suffixOrder (read : I → Prop) {n : ℕ} (r : Fin n ≃ {i : I // ¬read i}) (i : I) :
    i ∈ suffixOrder read r ↔ ¬read i :=
  mem_prefixOrder (fun i => ¬read i) r i

/-- A live triangle at the checkpoint has not previously opened. -/
theorem live_triangle_unopened (g : Graph) (hg : g.Nodup) (label : I → Offer)
    (read : I → Prop) {k : ℕ} (r : Fin k ≃ {i : I // read i}) {i : I}
    (h : Eligible (scan g ((prefixOrder read r).map label)).1 (label i)) : ¬ read i := by
  intro hi
  exact no_scanned_offer_eligible _ g hg _ (List.mem_map.mpr
    ⟨i, (mem_prefixOrder read r i).mpr hi, rfl⟩) h

/-- Late scan after the early ranking. -/
def prefixGraph (g : Graph) (label : I → Offer)
    (read : I → Prop) {k : ℕ} (r : Fin k ≃ {i : I // read i}) : Graph :=
  (scan g ((prefixOrder read r).map label)).1

theorem scan_prefix_then_suffix (g : Graph) (label : I → Offer)
    (read : I → Prop) {k n : ℕ} (r : Fin k ≃ {i : I // read i})
    (u : Fin n ≃ {i : I // ¬read i}) :
    (scan g (((prefixOrder read r) ++ (suffixOrder read u)).map label)).1 =
      terminalGraph (prefixGraph g label read r) (fun i => label i.val) u := by
  rw [List.map_append, scan_append]
  simp [terminalGraph, prefixGraph, suffixOrder, List.map_ofFn, Function.comp_def]


private theorem pairwise_ofFn_clock {n : ℕ} (x : I → ℝ) (f : Fin n → I)
    (h : StrictMono (x ∘ f)) : (List.ofFn f).Pairwise (fun i j => x i < x j) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.getElem_ofFn, List.getElem_ofFn]
  exact h (show (⟨i, by simpa using hi⟩ : Fin n) <
    ⟨j, by simpa using hj⟩ from hij)

/-- Given a full chronological order and the two side rankings, every early
    rank precedes every late rank. Therefore their concatenation is precisely
    the full order, not merely a list containing the same labels. -/
theorem chronological_split (x : I → ℝ) (hx : Function.Injective x)
    (s : ℝ) (read : I → Prop) (hcut : ∀ i, read i ↔ x i ≤ s)
    {m k n : ℕ} (full : Fin m ≃ I) (r : Fin k ≃ {i : I // read i})
    (u : Fin n ≃ {i : I // ¬read i})
    (hf : x ∈ chamber full)
    (he : (fun (i : {i : I // read i}) => x i.val) ∈ chamber r)
    (hl : (fun (i : {i : I // ¬read i}) => x i.val) ∈ chamber u) :
    List.ofFn (fun j => full j) = prefixOrder read r ++ suffixOrder read u := by
  classical
  have hp : (prefixOrder read r).Nodup := List.nodup_ofFn.mpr (Subtype.val_injective.comp r.injective)
  have hs : (suffixOrder read u).Nodup := List.nodup_ofFn.mpr (Subtype.val_injective.comp u.injective)
  have hd : (prefixOrder read r).Disjoint (suffixOrder read u) := by
    intro i hi hj
    exact (mem_suffixOrder read u i).mp hj ((mem_prefixOrder read r i).mp hi)
  have hperm : (List.ofFn fun j => full j).Perm (prefixOrder read r ++ suffixOrder read u) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr full.injective)
      (List.nodup_append.mpr ⟨hp, hs, fun a ha b hb hab => hd ha (hab ▸ hb)⟩)).mpr
    intro i
    rw [List.mem_ofFn, List.mem_append, mem_prefixOrder, mem_suffixOrder]
    exact ⟨fun _ => em (read i), fun _ => ⟨full.symm i, by simp⟩⟩
  have hsorted : (prefixOrder read r ++ suffixOrder read u).Pairwise (fun i j => x i < x j) := by
    refine List.pairwise_append.mpr ⟨pairwise_ofFn_clock x _ he, pairwise_ofFn_clock x _ hl, ?_⟩
    intro i hi j hj
    exact lt_of_le_of_lt ((hcut i).mp ((mem_prefixOrder read r i).mp hi))
      (lt_of_not_ge fun hh => (mem_suffixOrder read u j).mp hj ((hcut j).mpr hh))
  apply List.Perm.eq_of_pairwise (le := fun i j => x i ≤ x j) ?_ ?_ ?_ hperm
  · exact fun i j _ _ hij hji => hx (le_antisymm hij hji)

  · exact (pairwise_ofFn_clock x _ hf).imp fun h => le_of_lt h
  · exact hsorted.imp fun h => le_of_lt h

theorem terminalGraph_eq_continuation (g : Graph) (label : I → Offer)
    (x : I → ℝ) (hx : Function.Injective x)
    (s : ℝ) (read : I → Prop) (hcut : ∀ i, read i ↔ x i ≤ s)
    {m k n : ℕ} (full : Fin m ≃ I) (r : Fin k ≃ {i : I // read i})
    (u : Fin n ≃ {i : I // ¬read i})
    (hf : x ∈ chamber full)
    (he : (fun (i : {i : I // read i}) => x i.val) ∈ chamber r)
    (hl : (fun (i : {i : I // ¬read i}) => x i.val) ∈ chamber u) :
    terminalGraph g label full =
      terminalGraph (prefixGraph g label read r) (fun i => label i.val) u := by
  have h := congrArg (List.map label) (chronological_split x hx s read hcut full r u hf he hl)
  simp only [List.map_ofFn, Function.comp_def] at h
  unfold terminalGraph
  rw [h]
  exact scan_prefix_then_suffix g label read r u


section Probability

variable [Fintype I]

/-- The full clock event for a test on the terminal graph. -/
noncomputable def graphRankEvent {m : ℕ} (e : Fin m ≃ I) (g : Graph)
    (label : I → Offer) (P : Graph → Bool) : Set (I → ℝ) :=
  rankingEvent ((rankOutcomeLaw e).outcomes.filter fun q => P (terminalGraph g label q) = true)

theorem mem_graphRankEvent {m : ℕ} (e : Fin m ≃ I) (g : Graph)
    (label : I → Offer) (P : Graph → Bool) (x : I → ℝ) :
    x ∈ graphRankEvent e g label P ↔ ∃ q : Fin m ≃ I,
      x ∈ chamber q ∧ P (terminalGraph g label q) = true := by
  classical
  simp only [graphRankEvent, rankingEvent, Set.mem_iUnion, Subtype.exists, Finset.mem_filter]
  change (∃ q : Fin m ≃ I, ∃ _ : q ∈ (rankOutcomeLaw e).outcomes ∧
    P (terminalGraph g label q) = true, x ∈ chamber q) ↔ _
  have hm (q : Fin m ≃ I) : q ∈ (rankOutcomeLaw e).outcomes := by
    change q ∈ Finset.univ
    exact Finset.mem_univ q
  simp [hm, and_comm]

/-- The checkpoint cell specifies its opened clock history and requires all
    other coordinates to be later than the checkpoint. -/
def checkpointCell (s : ℝ) (read : I → Prop)
    (A : Set ({i : I // read i} → ℝ)) : Set (I → ℝ) :=
  {x | (fun (i : {i : I // read i}) => x i.val) ∈ A ∧
    (∀ i : {i : I // ¬read i}, s < x i.val)}

theorem graph_event_on_checkpoint (s : ℝ) (read : I → Prop) [DecidablePred read]
    {m k n : ℕ} (e : Fin m ≃ I) (r : Fin k ≃ {i : I // read i})
    (u : Fin n ≃ {i : I // ¬read i})
    (A : Set ({i : I // read i} → ℝ))
    (hA : A ⊆ chamber r ∩ Set.univ.pi (fun _ => Iic s))
    (g : Graph) (label : I → Offer) (P : Graph → Bool) :
    checkpointCell s read A ∩ graphRankEvent e g label P =
      checkpointCell s read A ∩ {x |
        (fun (i : {i : I // ¬read i}) => x i.val) ∈
          graphRankEvent u (prefixGraph g label read r) (fun i => label i.val) P} := by
  classical
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
  intro hc
  have he := (hA hc.1).1
  have hcut : ∀ i : I, read i ↔ x i ≤ s := by
    intro i
    constructor
    · intro hi
      exact (hA hc.1).2 ⟨i, hi⟩ (Set.mem_univ _)
    · intro hi
      by_contra hn
      exact (not_le_of_gt (hc.2 ⟨i, hn⟩)) hi
  rw [mem_graphRankEvent, mem_graphRankEvent]
  constructor
  · rintro ⟨q, hq, hP⟩
    have hx := injective_of_chamber hq
    have hlu : Function.Injective (fun (i : {i : I // ¬read i}) => x i.val) :=
      hx.comp Subtype.val_injective
    obtain ⟨z, hz⟩ := exists_chamber hlu
    have hn : n = Fintype.card {i : I // ¬read i} := by
      simpa using Fintype.card_congr u
    subst n
    exact ⟨z, hz, (terminalGraph_eq_continuation g label x hx s read hcut q r z hq he hz) ▸ hP⟩
  · rintro ⟨z, hz, hP⟩
    have hx : Function.Injective x := by
      intro i j hij
      by_cases hi : read i
      · have hj : read j := (hcut j).mpr (hij ▸ (hcut i).mp hi)
        have hh := (injective_of_chamber he : Function.Injective
          (fun (i : {i : I // read i}) => x i.val)) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hij
        exact congrArg Subtype.val hh
      · have hj : ¬read j := fun h => hi ((hcut i).mpr (hij.symm ▸ (hcut j).mp h))
        have hh := (injective_of_chamber hz : Function.Injective
          (fun (i : {i : I // ¬read i}) => x i.val)) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hij
        exact congrArg Subtype.val hh
    obtain ⟨q, hq⟩ := exists_chamber hx
    have hm : m = Fintype.card I := by simpa using Fintype.card_congr e
    subst m
    exact ⟨q, hq, (terminalGraph_eq_continuation g label x hx s read hcut q r z hq he hz).symm ▸ hP⟩


theorem measurable_graphRankEvent {m : ℕ} (e : Fin m ≃ I) (g : Graph)
    (label : I → Offer) (P : Graph → Bool) : MeasurableSet (graphRankEvent e g label P) := by
  unfold graphRankEvent rankingEvent
  exact MeasurableSet.iUnion fun _ => measurable_chamber _

/-- True finite continuation law for any terminal graph test. The conditioning
    fixes the set opened by a deterministic checkpoint, its chronological
    order, and any extra measurable opened-side information in `A`.
    After restarting from the resulting remaining graph, a uniform ordering
    of the unopened offers gives exactly the original conditional output law. -/
theorem terminal_prob_given_checkpoint (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (s : ℝ) (hpos : μ (Ioi s) ≠ 0)
    (read : I → Prop) [DecidablePred read]
    {m k n : ℕ} (e : Fin m ≃ I) (r : Fin k ≃ {i : I // read i})
    (u : Fin n ≃ {i : I // ¬read i})
    (A : Set ({i : I // read i} → ℝ)) (hmA : MeasurableSet A)
    (hA : A ⊆ chamber r ∩ Set.univ.pi (fun _ => Iic s))
    (hApos : (Measure.pi (fun _ : {i : I // read i} => μ)) A ≠ 0)
    (g : Graph) (label : I → Offer) (P : Graph → Bool) :
    (clockMeasure μ (checkpointCell s read A ∩ graphRankEvent e g label P) /
      clockMeasure μ (checkpointCell s read A)).toReal =
      prob (rankOutcomeLaw u)
        (fun z => P (terminalGraph (prefixGraph g label read r) (fun i => label i.val) z)) := by
  let ν := lateClock μ s
  let gₛ := prefixGraph g label read r
  let labelₛ : {i : I // ¬read i} → Offer := fun i => label i.val
  let B := graphRankEvent u gₛ labelₛ P
  let : IsProbabilityMeasure ν := ⟨lateClock_univ μ s hpos⟩
  let : NullSingletonClass ν := ⟨fun x => by simp [ν, lateClock, smul_apply]⟩
  have hB := measurable_graphRankEvent u gₛ labelₛ P
  have h := unread_given_time_prefix μ s hpos read A B hmA hB hApos
  dsimp only at h
  have hden : {x : I → ℝ | (fun (i : {i : I // read i}) => x i) ∈ A ∧
      (fun (i : {i : I // ¬read i}) => x i) ∈ Set.univ.pi (fun _ => Ioi s)} =
        checkpointCell s read A := by
    ext x
    simp [checkpointCell]
  rw [hden] at h
  rw [graph_event_on_checkpoint s read e r u A hA]
  change (clockMeasure μ (checkpointCell s read A ∩ {x | (fun i : {i : I // ¬ read i} =>
    x i) ∈ B}) / clockMeasure μ (checkpointCell s read A)).toReal = _
  have hnum : (checkpointCell s read A ∩ {x | (fun i : {i : I // ¬ read i} => x i) ∈ B}) =
      {x : I → ℝ | (fun (i : {i : I // read i}) => x i) ∈ A ∧
        (fun (i : {i : I // ¬read i}) => x i) ∈ B ∩ Set.univ.pi (fun _ => Ioi s)} := by
    ext x
    simp only [checkpointCell, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi,
      Set.mem_univ, forall_true_left, Set.mem_Ioi]
    tauto
  rw [hnum, h]
  exact (outcome_prob_eq_clock u ν (fun z => P (terminalGraph gₛ labelₛ z))).symm

end Probability

/-- Only offers which are live at the initial state can ever be accepted. -/
theorem accepted_initially_eligible (g : Graph) (order : List Offer) :
    ∀ t ∈ (scan g order).2, Eligible g t := by
  induction order generalizing g with
  | nil => simp [scan]
  | cons u us ih =>
    intro t ht
    by_cases hu : Eligible g u
    · rw [scan, ite_eq_left hu, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hu
      · exact eligible_iff_edges.mpr fun e he =>
          mem_of_mem_remove (eligible_iff_edges.mp (ih _ _ ht) e he)
    · exact ih g t (by simpa [scan, hu] using ht)

/-- Stale offers in the unopened list can be omitted at restart. This preserves
    both the final output and the complete sequence of accepted deletions. -/
theorem scan_only_initially_live (g : Graph) (order : List Offer) :
    scan g (order.filter fun t => decide (Eligible g t)) = scan g order := by
  apply scan_filter_of_rejected
  intro t ht
  exact decide_eq_true (accepted_initially_eligible g order t ht)

theorem restart_only_checkpoint_live (g : Graph) (label : I → Offer)
    (read : I → Prop) {k n : ℕ} (r : Fin k ≃ {i : I // read i})
    (u : Fin n ≃ {i : I // ¬read i}) :
    let gₛ := prefixGraph g label read r
    (scan gₛ ((List.ofFn fun j => label (u j).val).filter fun t => decide (Eligible gₛ t))).1 =
      terminalGraph gₛ (fun i => label i.val) u :=
  congrArg Prod.fst (scan_only_initially_live _ _)


section LiveProjection
variable [Fintype I]

private theorem project_clock_measure (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : I → Prop) [DecidablePred p] :
    MeasurePreserving (fun (x : I → ℝ) (i : {i : I // p i}) => x i.val)
      (clockMeasure ν) (Measure.pi fun _ : {i : I // p i} => ν) := by
  let νA := Measure.pi fun _ : {i : I // p i} => ν
  let νB := Measure.pi fun _ : {i : I // ¬p i} => ν
  have hf : MeasurePreserving Prod.fst (νA.prod νB) νA :=
    ⟨measurable_fst, by simp [Measure.map_fst_prod, νB]⟩
  exact hf.comp (measurePreserving_piEquivPiSubtypeProd (fun _ : I => ν) p)

/-- On the fixed-cut checkpoint cell, the actual initially live triangle
    clocks themselves have the product truncated law. The projection discards
    both opened and stale unopened offers. -/
theorem live_clocks_given_checkpoint (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : ℝ) (hpos : μ (Ioi s) ≠ 0) (read : I → Prop) [DecidablePred read]
    {k : ℕ} (r : Fin k ≃ {i : I // read i})
    (A : Set ({i : I // read i} → ℝ)) (hmA : MeasurableSet A)
    (hApos : (Measure.pi (fun _ : {i : I // read i} => μ)) A ≠ 0)
    (g : Graph) (label : I → Offer) :
    let p := fun i : {i : I // ¬read i} => Eligible (prefixGraph g label read r) (label i.val)
    ∀ (B : Set ({i // p i} → ℝ)), MeasurableSet B →
    clockMeasure μ
      (checkpointCell s read A ∩ {x | (fun (i : {i // p i}) => x i.val.val) ∈ B}) /
      clockMeasure μ (checkpointCell s read A) =
      (Measure.pi (fun _ : {i // p i} => lateClock μ s)) B := by
  dsimp only
  intro B hB
  let p := fun i : {i : I // ¬ read i} => Eligible (prefixGraph g label read r) (label i.val)
  let : DecidablePred p := fun _ => inferInstanceAs (Decidable (Eligible _ _))
  let ν := lateClock μ s
  let : IsProbabilityMeasure ν := ⟨lateClock_univ μ s hpos⟩
  let proj := fun (x : {i : I // ¬read i} → ℝ) (i : {i // p i}) => x i.val
  have hp := project_clock_measure ν p
  have h := unread_given_time_prefix μ s hpos read A (proj ⁻¹' B)
    hmA (hp.measurable hB) hApos
  dsimp only at h
  have hpB : (Measure.pi (fun _ : {i : I // ¬read i} => lateClock μ s)) (proj ⁻¹' B) =
      (Measure.pi (fun _ : {i // p i} => lateClock μ s)) B :=
    hp.measure_preimage hB.nullMeasurableSet
  rw [hpB] at h
  convert h using 3 <;> ext x <;>
    simp only [checkpointCell, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi,
      Set.mem_univ, forall_true_left, Set.mem_Ioi, proj, Set.mem_preimage]
  tauto


end LiveProjection
end JSP960.RemovalTerminalLaw

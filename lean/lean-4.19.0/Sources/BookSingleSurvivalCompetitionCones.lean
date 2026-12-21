module

public import BookSingleSurvivalPriorCompetition
public import BookSingleSurvivalConcreteBlocks
@[expose] public section

/-!
# Private competitor tests use disjoint occurrence-coordinate cones

The coordinates here are occurrence addresses, not real triangle types.
The difference is essential: physical labels and even physical offers
can be shared freely by incomparable cones. The product rule later uses
only the private coordinate supports.
-/
namespace JSP960.BookSingleSurvival.CompetitionCones
open TerminalInvariants RemovalProcess Catalog Eager Replay
open scoped List
universe u v
noncomputable section

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
variable {V : Type v} [LinearOrder V]

def word (o : Address Root g os L) : List (OfferType os) :=
  o.1.history.back.reverse ++ [o.2]

def Cone (o : Address Root g os L) : Set (Address Root g os L) :=
  {q | q.1.root = o.1.root ∧ word o <+: word q}

@[simp] theorem self_cone (o : Address Root g os L) : o ∈ Cone o :=
  ⟨rfl,⟨[],by simp⟩⟩

theorem read_in_cone (o : Address Root g os L) (fuel : Nat)
    (hCap : o.1.history.back.length + fuel ≤ L)
    (get : Address Root g os L → V) (q : Address Root g os L)
    (h : q ∈ localReplay o fuel get) : q ∈ Cone o := by
  rcases List.mem_cons.mp h with rfl | h
  · exact self_cone q
  obtain ⟨p,hp,hcall⟩ := scanner_read_path _ _ _ _ _ h
  obtain ⟨cq,T⟩ := q
  change cq = follow o.1 (o.2::p) at hcall
  subst cq
  refine ⟨follow_root _ _,?_⟩
  unfold word
  rw [follow_history _ _ (by simp; omega),List.reverse_append,List.reverse_reverse]
  exact ⟨p ++ [T],by simp [List.append_assoc]⟩

/-- A full hypothetical off-path branch, including the chosen clock in
its threshold, is unchanged when values outside its cone are changed. -/
theorem branch_congr (o : Address Root g os L) (fuel : Nat)
    (hCap : o.1.history.back.length + fuel ≤ L)
    (g₁ g₂ : Address Root g os L → V) (h : ∀ q ∈ Cone o, g₁ q = g₂ q) :
    (callScan (nextCall o) fuel (g₁ o)).run g₁ =
      (callScan (nextCall o) fuel (g₂ o)).run g₂ := by
  have hh := run_congr_of_reads (callScan (nextCall o) fuel (g₁ o)) g₁ g₂
    (fun q hq => h q (read_in_cone o fuel hCap g₁ q (List.mem_cons_of_mem _ hq)))
  exact hh.trans (by rw [h o (self_cone o)])

theorem cone_disjoint_of_root_ne (o p : Address Root g os L)
    (h : o.1.root ≠ p.1.root) : Disjoint (Cone o) (Cone p) :=
  Set.disjoint_left.mpr fun _ h1 h2 => h (h1.1.symm.trans h2.1)

theorem cone_disjoint_of_incomparable (o p : Address Root g os L)
    (h : ¬ (word o <+: word p)) (h' : ¬ (word p <+: word o)) :
    Disjoint (Cone o) (Cone p) := by
  refine Set.disjoint_left.mpr fun q ho hp => ?_
  rcases List.prefix_or_prefix_of_prefix ho.2 hp.2 with j | j
  · exact h j
  · exact h' j

/-- Competitors on different layers of the same retained path, and
different competitors on the same layer, branch at a different
logical occurrence. -/
theorem divergent_extensions_incomparable
    {T : Type*} (pre tail extra : List T) {a b : T} (h : a ≠ b) :
    ¬ (pre ++ a :: tail <+: pre ++ b :: extra) ∧
    ¬ (pre ++ b :: extra <+: pre ++ a :: tail) := by
  have core {a b : T} (ta tb : List T) (h : a ≠ b) :
      ¬ (pre ++ a :: ta <+: pre ++ b :: tb) := by
    rintro ⟨rest,hr⟩
    have hx : (a::ta) ++ rest = b::tb :=
      List.append_cancel_left (by simpa only [List.append_assoc] using hr)
    exact h (List.cons.inj hx).1
  exact ⟨core _ _ h,core _ _ h.symm⟩

/-- The raw name of a local candidate at a bounded root path. -/
theorem word_on_path (r : Root) (focus : Finset (HostEdge g))
    (path : List (OfferType os)) (hLen : path.length ≤ L) (T : OfferType os) :
    word (follow (rootCall (L:=L) r focus) path,T) = path ++ [T] := by
  unfold word
  rw [follow_history _ _ (by simpa [rootCall,History.empty] using hLen)]
  simp [rootCall,History.empty]

/-- Off-path subtrees at two different branch points have disjoint
supports. The hypotheses identify where the first words disagree. -/
theorem two_competitors_disjoint (o p : Address Root g os L)
    (pre tail extra : List (OfferType os)) (a b : OfferType os)
    (ha : word o = pre ++ a :: tail) (hb : word p = pre ++ b :: extra)
    (hne : a ≠ b) : Disjoint (Cone o) (Cone p) := by
  obtain ⟨h,h'⟩ := divergent_extensions_incomparable pre tail extra hne
  apply cone_disjoint_of_incomparable
  · simpa only [ha,hb] using h
  · simpa only [ha,hb] using h'

section Probability
open MeasureTheory
open JSP960.BookSingleSurvival.BlockAssembly JSP960.BookSingleSurvival.ConcreteBlocks
open scoped BigOperators ENNReal

variable [Fintype Root]
variable {I : Type*} [Fintype I] [DecidableEq I]

def assignCone (a : I → Address Root g os L) (q : Address Root g os L) : Option I := by
  classical
  exact if h : ∃ i, q ∈ Cone (a i) then some (Classical.choose h) else none

omit [Fintype Root] [DecidableEq I] in
theorem assignCone_of_mem (a : I → Address Root g os L)
    (hide : ∀ i j, i ≠ j → Disjoint (Cone (a i)) (Cone (a j)))
    (i : I) (q : Address Root g os L) (hq : q ∈ Cone (a i)) :
    assignCone a q = some i := by
  let h : ∃ j, q ∈ Cone (a j) := ⟨i,hq⟩
  rw [assignCone, dite_eq_left h]
  congr
  by_contra hn
  exact Set.disjoint_left.mp (hide (Classical.choose h) i hn) (Classical.choose_spec h) hq

/-- Extend a cone block to a whole tape. Its out-of-cone coordinate
fillers are arbitrary; none is ever seen by that branch. -/
def fillCone (a : I → Address Root g os L) (i : I)
    (x : BlockTape (assignCone a) (some i)) : Address Root g os L → ℝ :=
  fun o => if h : assignCone a o = some i then x ⟨o,h⟩ else 0

omit [Fintype Root] in
theorem fillCone_measurable (a : I → Address Root g os L) (i : I)
    (o : Address Root g os L) :
    Measurable fun y : BlockTape (assignCone a) (some i) => fillCone a i y o := by
  unfold fillCone
  split
  · exact measurable_pi_apply _
  · exact measurable_const

def allowedCompetitor (a : I → Address Root g os L) (i : I) (fuel : I → Nat) (cut : I → ℝ) :
    Set (BlockTape (assignCone a) (some i)) :=
  {x | fillCone a i x (a i) < cut i →
    ((callScan (nextCall (a i)) (fuel i) (fillCone a i x (a i))).run (fillCone a i x)).2 = false}

theorem allowedCompetitor_measurable (a : I → Address Root g os L) (i : I)
    (fuel : I → Nat) (cut : I → ℝ) :
    MeasurableSet (allowedCompetitor a i fuel cut) := by
  classical
  have hs : MeasurableSet {x : BlockTape (assignCone a) (some i) | fillCone a i x (a i) < cut i} :=
    measurableSet_lt (fillCone_measurable a i (a i)) measurable_const
  have hh := dynamic_scanner_event_measurable (fun o => catalog (nextCall o)) (fuel i)
    (catalog (nextCall (a i))) (a i) (fillCone a i) (fillCone_measurable a i) (fun p => p.2 = false)
  have he : allowedCompetitor a i fuel cut =
      {x | fillCone a i x (a i) < cut i}ᶜ ∪
      {x | ((callScan (nextCall (a i)) (fuel i) (fillCone a i x (a i))).run (fillCone a i x)).2 = false} := by
    ext x
    simp only [allowedCompetitor,Set.mem_ofPred_eq,Set.mem_union,Set.mem_compl_iff]
    tauto
  rw [he]
  exact hs.compl.union hh

/-- With fixed cutoffs, all off-chain competitors in incomparable
cones pay exactly the product of their local failure probabilities.
Unqueried clocks do not need to be generated by any real-type copying.
The dynamic chosen-cutoff likelihood needs a separate integral over
the distinct named path clocks. -/
theorem fixed_cutoff_factorization (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : I → Address Root g os L)
    (hide : ∀ i j, i ≠ j → Disjoint (Cone (a i)) (Cone (a j)))
    (fuel : I → Nat) (hCap : ∀ i, (a i).1.history.back.length + fuel i ≤ L)
    (cut : I → ℝ) :
    (Measure.pi (fun _ : Address Root g os L => μ))
      {get | ∀ i, get (a i) < cut i →
        ((callScan (nextCall (a i)) (fuel i) (get (a i))).run get).2 = false} =
    ∏ i, (Measure.pi (fun _ : {q // assignCone a q = some i} => μ))
      (allowedCompetitor a i fuel cut) := by
  classical
  let B := BlockTape (assignCone a)
  let K : ∀ i : Option I, Set (B i)
    | none => Set.univ
    | some i => allowedCompetitor a i fuel cut
  let F : (∀ i, B i) → Address Root g os L → ℝ := flatten (assignCone a)
  let E : Set (Address Root g os L → ℝ) := {get | ∀ i, get (a i) < cut i →
        ((callScan (nextCall (a i)) (fuel i) (get (a i))).run get).2 = false}
  have hK (i : Option I) : MeasurableSet (K i) := by
    cases i
    · exact MeasurableSet.univ
    · exact allowedCompetitor_measurable a _ fuel cut
  have hPre : F ⁻¹' E = Set.univ.pi K := by
    ext x
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq,Set.mem_univ_pi]
    have hf (i : I) (q : Address Root g os L) (hq : q ∈ Cone (a i)) :
        fillCone a i (x (some i)) q = F x q := by
      have he := assignCone_of_mem a hide i q hq
      unfold fillCone F flatten
      simp only [dite_eq_left he]
      let left : {j : Option I // assignCone a q = j} := ⟨some i,he⟩
      let right : {j : Option I // assignCone a q = j} := ⟨assignCone a q,rfl⟩
      have hr : left = right := Subtype.ext he.symm
      exact congrArg (fun j : {j : Option I // assignCone a q = j} =>
        x j.1 ⟨q,j.2⟩) hr
    have same (i : I) :
        F x (a i) = fillCone a i (x (some i)) (a i) ∧
        (callScan (nextCall (a i)) (fuel i) (F x (a i))).run (F x) =
          (callScan (nextCall (a i)) (fuel i) (fillCone a i (x (some i)) (a i))).run
            (fillCone a i (x (some i))) :=
      ⟨(hf i _ (self_cone _)).symm, branch_congr (a i) (fuel i) (hCap i) _ _
        (fun q hq => (hf i q hq).symm)⟩
    constructor
    · intro hh i
      cases i with
      | none => exact Set.mem_univ _
      | some i =>
        change fillCone a i (x (some i)) (a i) < cut i → _
        rw [← (same i).2, ← (same i).1]
        exact hh i
    · intro hh i
      have hj := hh (some i)
      change fillCone a i (x (some i)) (a i) < cut i → _ at hj
      rw [← (same i).2, ← (same i).1] at hj
      exact hj
  have hE : MeasurableSet E := by
    have hEQ : E = ⋂ i, {get : Address Root g os L → ℝ | get (a i) < cut i →
        ((callScan (nextCall (a i)) (fuel i) (get (a i))).run get).2 = false} := by
      ext x
      simp [E]
    rw [hEQ]
    apply MeasurableSet.iInter
    intro i
    have hs : MeasurableSet {get : Address Root g os L → ℝ | get (a i) < cut i} :=
      measurableSet_lt (measurable_pi_apply _) measurable_const
    have hh := dynamic_scanner_event_measurable (fun o => catalog (nextCall o)) (fuel i)
      (catalog (nextCall (a i))) (a i) (fun (x : Address Root g os L → ℝ) => x)
      measurable_pi_apply (fun p => p.2 = false)
    have he : {get : Address Root g os L → ℝ | get (a i) < cut i →
        ((callScan (nextCall (a i)) (fuel i) (get (a i))).run get).2 = false} =
      {get : Address Root g os L → ℝ | get (a i) < cut i}ᶜ ∪
      {get | ((callScan (nextCall (a i)) (fuel i) (get (a i))).run get).2 = false} := by
        ext x
        simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_compl_iff]
        tauto
    rw [he]
    exact hs.compl.union hh
  change (Measure.pi (fun _ : Address Root g os L => μ)) E = _
  rw [← (flatten_preserves μ (assignCone a)).measure_preimage hE.nullMeasurableSet]
  change (Measure.pi (fun i : Option I => Measure.pi (fun _ : {q // assignCone a q = i} => μ)))
    (F ⁻¹' E) = _
  rw [hPre,Measure.pi_pi,Fintype.prod_option]
  simp [K]

end Probability

end
end JSP960.BookSingleSurvival.CompetitionCones

module

public import BookSingleSurvivalCompetitionConditioning
@[expose] public section

/-!
# Candidate success pays its raw clock exactly once

A candidate's private raw priority is independent of its genuine child
replay. The child uses that value as its threshold but never reads the
parent occurrence's own clock. This separates the one-clock integral
from the two-resource survival probability used in the path ledger.
-/
namespace JSP960.BookSingleSurvival.CandidateIntegral
open MeasureTheory
open scoped BigOperators ENNReal
universe u
noncomputable section

variable {O : Type u} [DecidableEq O]

abbrev Rest (a : O) := {o : O // o ≠ a} → ℝ

def withClock (a : O) (x : ℝ × Rest a) (q : O) : ℝ :=
  if h : q = a then x.1 else x.2 ⟨q,h⟩

@[simp] theorem withClock_self (a : O) (x : ℝ × Rest a) : withClock a x a = x.1 := by
  simp [withClock]

theorem withClock_measurable (a : O) : Measurable (withClock a) := by
  apply measurable_pi_iff.mpr
  intro q
  unfold withClock
  split
  · exact measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

variable [Fintype O]

theorem withClock_preserves (μ : Measure ℝ) [SigmaFinite μ] (a : O) :
    MeasurePreserving (withClock a) (μ.prod (Measure.pi (fun _ : {o : O // o ≠ a} => μ)))
      (Measure.pi (fun _ : O => μ)) := by
  refine ⟨withClock_measurable a,(Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (withClock_measurable a)
    (MeasurableSet.pi Set.countable_univ (fun i _ => hs i))]
  have hEq : withClock a ⁻¹' Set.univ.pi s =
      s a ×ˢ Set.univ.pi (fun q : {o : O // o ≠ a} => s q.1) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod]
    constructor
    · intro h
      exact ⟨by simpa using h a,fun q => by simpa [withClock,q.2] using h q.1⟩
    · intro h q
      by_cases he : q = a
      · subst q
        simpa using h.1
      · simpa [withClock,he] using h.2 ⟨q,he⟩
  rw [hEq,Measure.prod_prod,Measure.pi_pi]
  have hEr : ∏ x ∈ Finset.univ.erase a, μ (s x) = ∏ x : {o : O // o ≠ a}, μ (s x.1) :=
    Finset.prod_subtype _ (by intro x; simp) _
  rw [← hEr]
  exact Finset.mul_prod_erase Finset.univ (fun x => μ (s x)) (Finset.mem_univ a)

section Concrete
open TerminalInvariants RemovalProcess Catalog Eager Replay CompetitionCones CompetitionConditioning

variable {Root : Type*} [Fintype Root] {g : Graph} {os : List Offer} {L : Nat}

local instance : DecidableEq (Address Root g os L) := Classical.decEq _

omit [Fintype Root] in
private theorem no_self_in_child_reads (o : Address Root g os L) (fuel : Nat)
    (hCap : o.1.history.back.length + fuel ≤ L)
    (cut : ℝ) (get : Address Root g os L → ℝ) :
    o ∉ ((callScan (nextCall o) fuel cut).run get).1 := by
  intro h
  obtain ⟨p,hp,hOwn⟩ := scanner_read_path _ _ _ _ _ h
  change o.1 = follow o.1 (o.2 :: p) at hOwn
  have hHist := follow_history o.1 (o.2 :: p) (by simp; omega)
  rw [← hOwn] at hHist
  have hl := congrArg List.length hHist
  simp at hl
  omega

omit [Fintype Root] in
/-- A fixed-threshold replay ignores the former selected clock. -/
theorem child_ignores_parent_clock (o : Address Root g os L) (fuel : Nat)
    (hCap : o.1.history.back.length + fuel ≤ L) (cut : ℝ)
    (x y : ℝ) (rest : Rest o) :
    (callScan (nextCall o) fuel cut).run (withClock o (x,rest)) =
      (callScan (nextCall o) fuel cut).run (withClock o (y,rest)) := by
  apply run_congr_of_reads
  intro q hq
  have hne : q ≠ o := by
    intro he
    subst q
    exact no_self_in_child_reads o fuel hCap cut _ hq
  simp [withClock,hne]

def childPass (o : Address Root g os L) (fuel : Nat) (t : ℝ)
    (rest : Rest o) : Prop :=
  ((callScan (nextCall o) fuel t).run (withClock o (0,rest))).2 = true

/-- The integral is with respect to exactly one raw clock; the inner
probability is over independent proper descendants. It is an equality
for the actual bounded occurrence recursion. -/
theorem raw_acceptance_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (o : Address Root g os L) (fuel : Nat) (hCap : o.1.history.back.length + fuel ≤ L)
    (s : ℝ) :
    (Measure.pi (fun _ : Address Root g os L => μ))
      {get | get o < s ∧ ¬rawFailed o fuel get} =
    ∫⁻ t in Set.Iio s, (Measure.pi (fun _ : {q : Address Root g os L // q ≠ o} => μ))
      {rest | childPass o fuel t rest} ∂μ := by
  classical
  let D := Measure.pi (fun _ : {q : Address Root g os L // q ≠ o} => μ)
  let E : Set (Address Root g os L → ℝ) :=
    {get | get o < s ∧ ¬rawFailed o fuel get}
  have hE : MeasurableSet E := (measurableSet_lt (measurable_pi_apply _) measurable_const).inter
    (rawFailed_measurable o fuel (fun x => x) measurable_pi_apply).compl
  change (Measure.pi (fun _ : Address Root g os L => μ)) E = _
  rw [← (withClock_preserves μ o).measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply (hE.preimage (withClock_measurable o)), ← lintegral_indicator measurableSet_Iio]
  refine lintegral_congr fun x => ?_
  by_cases hx : x < s
  · have hP : Prod.mk x ⁻¹' (withClock o ⁻¹' E) = {rest | childPass o fuel x rest} := by
      ext rest
      simp only [Set.mem_preimage,E,Set.mem_ofPred_eq,withClock_self,hx,true_and, rawFailed,childPass]
      rw [child_ignores_parent_clock o fuel hCap x x 0 rest]
      simp
    rw [hP,Set.indicator_of_mem (show x ∈ Set.Iio s from hx)]
  · have hP : Prod.mk x ⁻¹' (withClock o ⁻¹' E) = ∅ := by
      ext rest
      simp [E,hx]
    rw [hP,measure_empty,Set.indicator_of_notMem (show x ∉ Set.Iio s from hx)]

/-- One competitor's factor is exactly one minus that clock integral,
not an independent pair of guesses for its two resources. -/
theorem raw_failure_complement (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (o : Address Root g os L) (fuel : Nat) (hCap : o.1.history.back.length + fuel ≤ L)
    (s : ℝ) :
    (Measure.pi (fun _ : Address Root g os L => μ))
      {get | get o < s → rawFailed o fuel get} =
    1 - ∫⁻ t in Set.Iio s, (Measure.pi (fun _ : {q : Address Root g os L // q ≠ o} => μ))
      {rest | childPass o fuel t rest} ∂μ := by
  classical
  let E : Set (Address Root g os L → ℝ) := {get | get o < s ∧ ¬rawFailed o fuel get}
  have hE : MeasurableSet E := (measurableSet_lt (measurable_pi_apply _) measurable_const).inter
    (rawFailed_measurable o fuel (fun x => x) measurable_pi_apply).compl
  have he : {get : Address Root g os L → ℝ | get o < s → rawFailed o fuel get} = Eᶜ := by
    ext x
    simp only [E,Set.mem_ofPred_eq,Set.mem_compl_iff]
    tauto
  rw [he,measure_compl hE (measure_lt_top _ _).ne,measure_univ,raw_acceptance_integral μ o fuel hCap s]

private theorem pi_single_event {J : Type*} [Fintype J] {B : J → Type*}
    [∀ j, MeasurableSpace (B j)] (μ : ∀ j, Measure (B j))
    [∀ j, IsProbabilityMeasure (μ j)] (i : J) (U : Set (B i)) :
    (Measure.pi μ) {x | x i ∈ U} = μ i U := by
  classical
  let K (j : J) : Set (B j) := if h : j = i then {y | h ▸ y ∈ U} else Set.univ
  have hi : K i = U := by simp [K]
  have hEq : {x : ∀ j, B j | x i ∈ U} = Set.univ.pi K := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_univ_pi]
    constructor
    · intro hi j
      by_cases h : j = i
      · subst j
        simpa [K] using hi
      · simp [K,h]
    · intro hx
      exact hi ▸ hx i
  rw [hEq,Measure.pi_pi,Finset.prod_eq_single i (fun j _ h => by simp [K,h]) (by simp),hi]

/-- Regrouping the cone leaves its one-factor marginal unchanged. -/
theorem local_failure_integral {I : Type*} [Fintype I] [DecidableEq I]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : I → Address Root g os L)
    (hide : ∀ i j, i ≠ j → Disjoint (Cone (a i)) (Cone (a j)))
    (fuel : I → Nat) (hCap : ∀ i, (a i).1.history.back.length + fuel i ≤ L)
    (cut : I → ℝ) (i : I) :
    (Measure.pi (fun _ : {q // assignCone a q = some i} => μ)) (allowedCompetitor a i fuel cut) =
    1 - ∫⁻ t in Set.Iio (cut i), (Measure.pi (fun _ : {q : Address Root g os L // q ≠ a i} => μ))
      {rest | childPass (a i) (fuel i) t rest} ∂μ := by
  classical
  let E : Set (Address Root g os L → ℝ) := {get | get (a i) < cut i → rawFailed (a i) (fuel i) get}
  have hE : MeasurableSet E := by
    have he : E = {get : Address Root g os L → ℝ | get (a i) < cut i}ᶜ ∪
        {get | rawFailed (a i) (fuel i) get} := by
      ext x
      simp [E,imp_iff_not_or]
    rw [he]
    exact (measurableSet_lt (measurable_pi_apply _) measurable_const).compl.union
      (rawFailed_measurable _ _ (fun x => x) measurable_pi_apply)
  let F := BlockAssembly.flatten (assignCone a)
  have hPre : F ⁻¹' E = {x | x (some i) ∈ allowedCompetitor a i fuel cut} := by
    ext x
    have hf (q : Address Root g os L) (hq : q ∈ Cone (a i)) :
        fillCone a i (x (some i)) q = F x q := by
      have he := assignCone_of_mem a hide i q hq
      unfold fillCone F BlockAssembly.flatten
      simp only [dite_eq_left he]
      let left : {j : Option I // assignCone a q = j} := ⟨some i,he⟩
      let right : {j : Option I // assignCone a q = j} := ⟨assignCone a q,rfl⟩
      exact congrArg (fun j : {j : Option I // assignCone a q = j} =>
        x j.1 ⟨q,j.2⟩) (show left = right from Subtype.ext he.symm)
    change (F x (a i) < cut i → rawFailed (a i) (fuel i) (F x)) ↔
      (fillCone a i (x (some i)) (a i) < cut i → rawFailed (a i) (fuel i) (fillCone a i (x (some i))))
    unfold rawFailed
    rw [branch_congr (a i) (fuel i) (hCap i) _ _ (fun q hq => (hf q hq).symm),
      hf _ (self_cone _)]
  have heq := (BlockAssembly.flatten_preserves μ (assignCone a)).measure_preimage hE.nullMeasurableSet
  change (Measure.pi (fun j : Option I => Measure.pi (fun _ : {q // assignCone a q = j} => μ)))
    (F ⁻¹' E) = (Measure.pi (fun _ : Address Root g os L => μ)) E at heq
  rw [hPre,pi_single_event] at heq
  exact heq.trans (raw_failure_complement μ (a i) (fuel i) (hCap i) (cut i))

/-- Exact finite-depth independent occurrence recursion at any concrete
call. Heterogeneous candidates keep their own child law; no
regularity or asymptotic approximation is used in this identity. -/
theorem private_call_recursion (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c : Call Root g os L) (j : Nat) (hCap : c.history.back.length + j ≤ L) (s : ℝ) :
    (Measure.pi (fun _ : Address Root g os L => μ)) {get | ((callScan c (j+1) s).run get).2 = true} =
    ∏ o : {o // o ∈ catalog c}, (1 - ∫⁻ t in Set.Iio s,
      (Measure.pi (fun _ : {q : Address Root g os L // q ≠ o.1} => μ))
      {rest | childPass o.1 j t rest} ∂μ) := by
  classical
  let S := {o // o ∈ catalog c}
  let a : S → Address Root g os L := Subtype.val
  have ho (p : S) : (a p).1 = c := (catalog_mem.mp p.2).1
  have hDis (p q : S) (hne : p ≠ q) : Disjoint (Cone (a p)) (Cone (a q)) := by
    have hT : (a p).2 ≠ (a q).2 := by
      intro hh
      exact hne (Subtype.ext (Prod.ext ((ho p).trans (ho q).symm) hh))
    apply two_competitors_disjoint (pre:=c.history.back.reverse) (tail:=[]) (extra:=[])
      (a p) (a q) (a p).2 (a q).2
    · unfold word
      rw [ho p]
    · unfold word
      rw [ho q]
    · exact hT
  have hc (p : S) : (a p).1.history.back.length + j ≤ L := by simpa only [ho p] using hCap
  have he : {get : Address Root g os L → ℝ | ((callScan c (j+1) s).run get).2 = true} =
      {get | ∀ (p : S), get (a p) < s → ((callScan (nextCall (a p)) j (get (a p))).run get).2 = false} := by
    ext get
    change ((scanner _ (j+1) s (catalog c)).run get).2 = true ↔ _
    rw [scanner_succ_survives_iff]
    constructor
    · exact fun h p => h p.1 p.2
    · exact fun h p hp => h ⟨p,hp⟩
  rw [he,fixed_cutoff_factorization μ a hDis (fun _ => j) hc (fun _ => s)]
  apply Finset.prod_congr rfl
  intro p _
  exact local_failure_integral μ a hDis (fun _ => j) hc (fun _ => s) p


end Concrete
end
end JSP960.BookSingleSurvival.CandidateIntegral

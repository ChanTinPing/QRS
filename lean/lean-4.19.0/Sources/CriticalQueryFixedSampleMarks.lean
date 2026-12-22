module

public import CriticalQueryFixedSampleTrace
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import RemovalTerminalLaw
@[expose] public section

/-!
# True host neighbor exposure and surplus marks

The queried sites are actual fresh host neighbors. An extra edge is emitted
exactly when its later endpoint is born, since previous processed vertices
cannot hit an undiscovered retained point and siblings are nonadjacent in a
triangle-free host. No Poisson or independence assumptions enter this step.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V : Type*} [DecidableEq V]

def NoTriangle (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → False

def hostHits (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (U : Finset V) :=
  U.filter (fun z => G.Adj x z)

def children (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (U S : Finset V) :=
  S ∩ hostHits G x U

theorem children_count_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (U : Finset V) (k h : ℕ) (hh : h ≤ k) :
    ((U.powersetCard k).filter (fun S => (children G x U S).card = h)).card =
      (hostHits G x U).card.choose h *
        (U \ hostHits G x U).card.choose (k - h) :=
  card_batch_count U (hostHits G x U) k h (filter_subset _ _) hh

/-- No previously processed parent hits a retained point still hidden.
Scanning the full fresh neighbor batch preserves this invariant. -/
def NoMissed (G : SimpleGraph V) (D U S : Finset V) : Prop :=
  ∀ u ∈ D, ∀ z ∈ S ∩ U, ¬G.Adj u z

theorem noMissed_step (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (D U S : Finset V) (h : NoMissed G D U S) :
    NoMissed G (insert x D) (U \ hostHits G x U) S := by
  intro u hu z hz
  have hs := (mem_inter.mp hz).1
  obtain ⟨hU,hNotBatch⟩ := mem_sdiff.mp (mem_inter.mp hz).2
  rcases mem_insert.mp hu with hu | hu
  · subst u
    exact fun he => hNotBatch (mem_filter.mpr ⟨hU, he⟩)
  · exact h u hu z (mem_inter.mpr ⟨hs,hU⟩)

theorem noMissed_restart (G : SimpleGraph V) (x : V) (D U S : Finset V)
    (h : NoMissed G D U S) : NoMissed G D (U.erase x) S := by
  intro u hu z hz
  exact h u hu z (mem_inter.mpr ⟨(mem_inter.mp hz).1,
    erase_subset _ _ (mem_inter.mp hz).2⟩)

/-- All already exposed neighbors of the newborn are exactly its parent and
its older endpoints. Including simultaneous siblings in the exposure set is
legitimate: triangle-freeness rules out every sibling edge. -/
theorem born_neighborSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (x z : V) (D old U S : Finset V) (hPast : NoMissed G D U S)
    (hTF : NoTriangle G) (hz : z ∈ children G x U S) :
    hostHits G z (D ∪ (insert x old) ∪ children G x U S) =
      insert x (hostHits G z old) := by
  have hzS := (mem_inter.mp hz).1
  obtain ⟨hzU,hxz⟩ := mem_filter.mp (mem_inter.mp hz).2
  ext y
  simp only [hostHits, mem_filter, mem_union, mem_insert]
  constructor
  · rintro ⟨(hy | hy | hy) | hy, hzy⟩
    · exact (hPast y hy z (mem_inter.mpr ⟨hzS,hzU⟩) hzy.symm).elim
    · exact Or.inl hy
    · exact Or.inr ⟨hy,hzy⟩
    · have hxy := (mem_filter.mp (mem_inter.mp hy).2).2
      exact (hTF x z y hxz hxy hzy).elim
  · rintro (rfl | ⟨hy,hzy⟩)
    · exact ⟨Or.inl (Or.inr (Or.inl rfl)), hxz.symm⟩
    · exact ⟨Or.inl (Or.inr (Or.inr hy)), hzy⟩

/-- Include the already exposed two-step incidences in C. A fresh h≥2 site
pays h−1, which bounds h up to factor two; nonfresh sites pay the whole h. -/
theorem clip_budget (C F : Finset V) (h : V → ℕ) (hFC : F ⊆ C) :
    (∑ z ∈ C, h z) ≤
      (F.filter (fun z => h z = 1)).card +
        2 * ((∑ z ∈ C, h z) - (F.filter (fun z => 1 ≤ h z)).card) := by
  classical
  let f := fun z : V => if z ∈ F ∧ 1 ≤ h z then 1 else 0
  let s := fun z : V => if z ∈ F ∧ h z = 1 then 1 else 0
  have hf : ∀ z, f z ≤ h z := by
    intro z
    by_cases hz : z ∈ F ∧ 1 ≤ h z
    · simp [f,hz]
    · simp [f,hz]
  have he : ∀ z, h z + 2 * f z ≤ s z + 2 * h z := by
    intro z
    by_cases hz : z ∈ F
    · by_cases ho : h z = 1
      · simp [f,s,hz,ho]
      · by_cases hq : 1 ≤ h z
        · simp only [f,s,hz,hq,ho,true_and,ite_true,ite_false]; omega
        · simp only [f,s,hz,hq,ho,true_and,ite_false]; omega
    · simp [f,s,hz]; omega
  have hf' : (∑ z ∈ C, f z) ≤ ∑ z ∈ C, h z := sum_le_sum (fun z _ => hf z)
  have he' := sum_le_sum (s := C) (fun z _ => he z)
  simp only [sum_add_distrib, ← mul_sum] at he'
  have hz (P : V → Prop) [DecidablePred P] :
      (∑ z ∈ C, if z ∈ F ∧ P z then 1 else 0) = (F.filter P).card := by
    have hv : C.filter (fun z => z ∈ F ∧ P z) = F.filter P := by
      ext z
      simp only [mem_filter]
      exact ⟨fun h' => h'.2, fun h' => ⟨hFC h'.1,h'⟩⟩
    rw [← sum_filter, hv]
    simp
  rw [show (∑ z ∈ C, f z) = _ from hz (fun z => 1 ≤ h z)] at hf' he'
  rw [show (∑ z ∈ C, s z) = _ from hz (fun z => h z = 1)] at he'
  omega

/-- Classify a singly tagged candidate by its actual unique older endpoint.
The bin function may in particular label consecutive FIFO intervals. -/
def singleMarked (G : SimpleGraph V) [DecidableRel G.Adj] {ι : Type*}
    [DecidableEq ι] (x : V) (U old : Finset V) (bin : V → ι) (j : ι) : Finset V :=
  (hostHits G x U).filter fun z =>
    (hostHits G z old).card = 1 ∧ j ∈ (hostHits G z old).image bin

theorem single_mark_count_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} [DecidableEq ι] (x : V) (U old : Finset V) (bin : V → ι) (j : ι)
    (k h : ℕ) (hh : h ≤ k) :
    ((U.powersetCard k).filter
      (fun S => (S ∩ singleMarked G x U old bin j).card = h)).card =
      (singleMarked G x U old bin j).card.choose h *
        (U \ singleMarked G x U old bin j).card.choose (k - h) :=
  card_batch_count U _ k h
    ((filter_subset _ _).trans (filter_subset _ _)) hh


/-- The original deletion output, with its unordered adjacency interpreted as
a simple graph; distances and BFS use the same retained edges. -/
def deletionHost (g : JSP960.TerminalInvariants.Graph) : SimpleGraph Nat where
  Adj a b := a ≠ b ∧ JSP960.TerminalInvariants.adjacent g a b
  symm := ⟨by
    intro a b h
    exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by
    intro a h
    exact h.1 rfl⟩

instance deletionHost_decAdj (g : JSP960.TerminalInvariants.Graph) :
    DecidableRel (deletionHost g).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ (_ ∈ g ∨ _ ∈ g)))

theorem deletionHost_noTriangle {g : JSP960.TerminalInvariants.Graph}
    (h : JSP960.TerminalInvariants.IsTerminal g) : NoTriangle (deletionHost g) := by
  intro a b c hab hac hbc
  exact h ⟨a,b,c,hab.1,hbc.1,hac.1.symm,hab.2,hbc.2,hac.2.symm⟩

open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw in
theorem exact_terminal_birth_marks {I : Type*} {n : ℕ} (g : Graph)
    (hg : g.Nodup) (hc : Canonical g) (label : I → Offer)
    (hcover : ∀ t, Eligible g t → ∃ i, label i = t) (r : Fin n ≃ I)
    (D old U S : Finset Nat) (x z : ℕ)
    (hPast : NoMissed (deletionHost (terminalGraph g label r)) D U S)
    (hz : z ∈ children (deletionHost (terminalGraph g label r)) x U S) :
    let G := deletionHost (terminalGraph g label r)
    hostHits G z (D ∪ insert x old ∪ children G x U S) = insert x (hostHits G z old) :=
  born_neighborSet _ x z D old U S hPast
    (deletionHost_noTriangle (terminalGraph_isTerminal g hg hc label hcover r)) hz


omit [DecidableEq V] in
/-- The raw bin rate's two-step count can be summed over old endpoints or
over candidate sites. This counts repeated hits with their full multiplicity. -/
theorem twoStep_incidence (G : SimpleGraph V) [DecidableRel G.Adj]
    (C old : Finset V) :
    (∑ z ∈ C, (hostHits G z old).card) =
      ∑ y ∈ old, (hostHits G y C).card := by
  simp only [hostHits, card_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun y _ => sum_congr rfl (fun z _ => by
    by_cases hz : G.Adj z y
    · simp only [hz, hz.symm, ite_true]
    · have hy : ¬G.Adj y z := fun h => hz h.symm
      simp only [hz, hy, ite_false]))
#print axioms twoStep_incidence

#print axioms exact_terminal_birth_marks

#print axioms children_count_exact
#print axioms noMissed_step
#print axioms born_neighborSet
#print axioms clip_budget
#print axioms single_mark_count_exact
end JSP960.CriticalQuery.FixedSample


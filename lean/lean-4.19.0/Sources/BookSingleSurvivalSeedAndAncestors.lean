module

public import BookSingleSurvivalReplay
public import BookJointSurvivalRepeatGeometry
@[expose] public section

/-!
# Geometric support of one- and two-arm book witnesses

This file reuses the joint proof's physical triangle/focus geometry.
It specializes that geometry to the actual occurrence presentation:
exactly one focus pivot, the child's two other resources, one or two
marked book tips, and one common stem for two histories on a common root.
The chronological construction of the full first-defect enrollment remains
a separate argument, as do signed/weighted off-path failures.
-/

namespace JSP960.BookSingleSurvival.SeedAndAncestors

open TerminalInvariants RemovalProcess Catalog Actual
open JSP960.BookJointSurvival
open scoped BigOperators

universe u

noncomputable section

local instance : DecidableEq Offer := Classical.decEq _

/-- Distinct physical triangles cannot have two common resources. This
uses the previously formalized two-focus enrollment geometry. -/
theorem common_focus_unique {T U : Offer} (hne : T ≠ U) {e f : Edge}
    (heT : e ∈ faceEdges T) (hfT : f ∈ faceEdges T)
    (heU : e ∈ faceEdges U) (hfU : f ∈ faceEdges U) : e = f := by
  by_contra hn
  have he := face_edge_endpoints heU
  have hf := face_edge_endpoints hfU
  have hsub := two_focus_resources_enroll_face heT hfT hn he.1 he.2 hf.1 hf.2
  have ht : faceVerts T = faceVerts U := Finset.eq_of_subset_of_card_le hsub (by simp [faceVerts_card])
  exact hne (offer_eq_of_verts_eq ht)

/-- A properly typed call is either a singleton root or the two resources
left over from its parent triangle. -/
def Regular (fc : FocusCall) : Prop :=
  (fc.parent = none ∧ fc.focus.card = 1) ∨
    ∃ T, fc.parent = some T ∧ fc.focus ⊆ faceEdges T ∧ fc.focus.card = 2

theorem focus_pivot_unique {fc : FocusCall} {T : Offer}
    (hreg : Regular fc) (hc : candidate fc.focus fc.parent T) :
    ∃ e, e ∈ faceEdges T ∩ fc.focus ∧ ∀ f ∈ faceEdges T ∩ fc.focus, f = e := by
  obtain ⟨heParent, e, heF, heT⟩ := hc
  refine ⟨e, Finset.mem_inter.mpr ⟨mem_faceEdges.mpr heT, heF⟩, ?_⟩
  intro f hf
  obtain ⟨hfT, hfF⟩ := Finset.mem_inter.mp hf
  rcases hreg with ⟨_, hcard⟩ | ⟨U, hU, hsub, _⟩
  · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    rw [hz] at heF hfF
    exact (Finset.mem_singleton.mp hfF).trans (Finset.mem_singleton.mp heF).symm
  · have hne : T ≠ U := by
      intro h
      exact heParent ((congrArg some h).trans hU.symm)
    exact common_focus_unique hne hfT (mem_faceEdges.mpr heT) (hsub hfF) (hsub heF)

/-- The canonical catalog preserves the singleton/paired geometry, and
each visited child owns exactly the two resources off its unique pivot. -/
theorem next_regular {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
    (hinit : ∀ T ∈ os, Eligible g T)
    {c : Call Root g os L} {o : Address Root g os L}
    (hr : Regular (physicalCall c)) (ho : o ∈ catalog c) :
    Regular (physicalCall (nextCall o)) := by
  let P := actualPresentation Root g os L hinit
  have hcat : o ∈ P.catalog c := ho
  obtain ⟨e, he, hu⟩ := focus_pivot_unique hr (P.sound c o hcat).2
  have hip : faceEdges o.2.1 ∩ (physicalCall c).focus = {e} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨he, hu⟩
  have hfocus : (physicalCall (nextCall o)).focus =
      faceEdges o.2.1 \ (physicalCall c).focus := P.childFocus c o hcat
  have hcard := Finset.card_sdiff_add_card_inter
    (faceEdges o.2.1) (physicalCall c).focus
  rw [hip, Finset.card_singleton, faceEdges_card] at hcard
  exact Or.inr ⟨o.2.1, P.childParent c o hcat,
    hfocus ▸ Finset.sdiff_subset, by rw [hfocus]; omega⟩

/-- The two anchor-to-tip spokes for a particular marked tip. -/
def tipSpokes (u v : Nat) (z : Nat) : Finset Edge := {edge u z, edge v z}

/-- Positive prescribed resources of the reduced one- or two-tip seed. -/
def markedSeed {J : Type*} (u v : Nat) (tip : J → Nat) (marks : Finset J) :
    Finset Edge :=
  marks.biUnion (fun i => tipSpokes u v (tip i))

theorem tipSpokes_disjoint {u v x y : Nat} (hx : x ≠ u ∧ x ≠ v)
    (hxy : x ≠ y) :
    Disjoint (tipSpokes u v x) (tipSpokes u v y) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  simp [tipSpokes] at he hf
  rcases he with rfl | rfl <;> rcases hf with heq | heq <;>
    rcases edge_eq_iff.mp heq with h | h <;> first
      | exact hxy h.2
      | exact hx.1 h.2
      | exact hx.2 h.2

theorem markedSeed_card {J : Type*} (u v : Nat) (huv : u ≠ v) (tip : J → Nat)
    (inj : Function.Injective tip) (away : ∀ i, tip i ≠ u ∧ tip i ≠ v)
    (marks : Finset J) :
    (markedSeed u v tip marks).card = 2 * marks.card := by
  classical
  have hdis : (↑marks : Set J).PairwiseDisjoint (fun i => tipSpokes u v (tip i)) := by
    intro i _ j _ hij
    exact tipSpokes_disjoint (away i) (fun he => hij (inj he))
  rw [markedSeed, Finset.card_biUnion hdis]
  have hc (i : J) : (tipSpokes u v (tip i)).card = 2 := by
    have hn : edge u (tip i) ≠ edge v (tip i) := by
      intro he
      rcases edge_eq_iff.mp he with h | h
      · exact huv h.1
      · exact (away i).2 h.2
    exact Finset.card_pair hn
  simp [hc, mul_comm]

/-- The reduced support contains both spokes even though each watched
root mentions only one. When both roots use one tip, that tip is counted
once. -/
theorem reduced_seed_two_roots {J : Type*} [DecidableEq J]
    (u v : Nat) (huv : u ≠ v) (tip : J → Nat)
    (inj : Function.Injective tip) (away : ∀ i, tip i ≠ u ∧ tip i ≠ v)
    (r s : Bool × J) :
    1 ≤ ({r.2, s.2} : Finset J).card ∧ ({r.2, s.2} : Finset J).card ≤ 2 ∧
    (markedSeed u v tip {r.2, s.2}).card = 2 * ({r.2, s.2} : Finset J).card ∧
    edge (if r.1 then u else v) (tip r.2) ∈ markedSeed u v tip {r.2, s.2} ∧
    edge (if s.1 then u else v) (tip s.2) ∈ markedSeed u v tip {r.2, s.2} := by
  refine ⟨Finset.card_pos.mpr ⟨r.2, by simp⟩,
    by simpa using Finset.card_insert_le r.2 ({s.2} : Finset J), markedSeed_card u v huv tip inj away _, ?_, ?_⟩
  · apply Finset.mem_biUnion.mpr
    exact ⟨r.2, by simp, by cases r.1 <;> simp [tipSpokes]⟩
  · apply Finset.mem_biUnion.mpr
    exact ⟨s.2, by simp, by cases s.1 <;> simp [tipSpokes]⟩

/-- The order of recorded occurrence ancestors is not a free
combinatorial permutation: two paths have one common stem. -/
def commonStem {T : Type*} [DecidableEq T] : List T → List T → List T
  | a :: as, b :: bs => if a = b then a :: commonStem as bs else []
  | _, _ => []

theorem commonStem_spec {T : Type*} [DecidableEq T] (a b p : List T) :
    p <+: commonStem a b ↔ p <+: a ∧ p <+: b := by
  induction a generalizing b p with
  | nil => cases p <;> simp [commonStem]
  | cons x xs ih =>
    cases b with
    | nil => cases p <;> simp [commonStem]
    | cons y ys =>
      cases p with
      | nil => simp
      | cons z zs =>
        by_cases he : x = y
        · subst y
          simp only [commonStem, ite_true, List.cons_prefix_cons, ih]
          tauto
        · simp only [commonStem, ite_eq_right he, List.cons_prefix_cons, List.prefix_nil]
          simp only [List.cons_ne_nil, false_iff]
          intro hh
          exact he (hh.1.1.symm.trans hh.2.1)

theorem pair_paths_share_exact_stem {T : Type*} [DecidableEq T] (a b : List T) :
    ∃ h x y, a = h ++ x ∧ b = h ++ y ∧
      ∀ z, z <+: a ∧ z <+: b ↔ z <+: h := by
  let h := commonStem a b
  have hself : h <+: h := ⟨[], by simp⟩
  obtain ⟨ha, hb⟩ := (commonStem_spec a b h).mp hself
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  exact ⟨h, p, q, hp.symm, hq.symm, fun z => (commonStem_spec a b z).symm⟩

/-- Every actual eager read, including above-threshold reads, belongs to
its canonical owner catalog and has regular singleton/paired focus. -/
theorem scanner_read_regular
    {Root : Type u} {V : Type*} [LinearOrder V] {g : Graph} {os : List Offer} {L : Nat}
    (hinit : ∀ T ∈ os, Eligible g T)
    (c : Call Root g os L) (fuel : Nat) (t : V)
    (get : Address Root g os L → V) (q : Address Root g os L)
    (hreg : Regular (physicalCall c))
    (hq : q ∈ ((Replay.callScan c fuel t).run get).1) :
    Regular (physicalCall q.1) ∧ q ∈ catalog q.1 := by
  induction fuel generalizing c t with
  | zero => simp [Replay.callScan, Eager.scanner, Program.run] at hq
  | succ j ih =>
    change q ∈ ((Eager.eagerStep (fun o v => Replay.callScan (nextCall o) j v)
      t (catalog c)).run get).1 at hq
    rcases Replay.eagerStep_trace_cover _ _ _ _ _ hq with h | ⟨a, ha, hchild⟩
    · have he := (catalog_mem.mp h).1
      exact ⟨he.symm ▸ hreg, he.symm ▸ h⟩
    · exact ih (nextCall a) (get a) (next_regular hinit hreg ha) hchild

/-- Concrete repeated reads distinguish reuse of a pivot by two different
logical calls from the alternative that two distinct pivots certify all
three physical labels already in the enrolled set. The first case must
be ruled out by the actual ordinary resource enrollment invariant. -/
theorem repeated_reads_focus_certificate
    {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
    {a d : Address Root g os L}
    (ha : Regular (physicalCall a.1)) (hd : Regular (physicalCall d.1))
    (hca : a ∈ catalog a.1) (hcd : d ∈ catalog d.1)
    (hkind : a.2.1 = d.2.1) (hne : a ≠ d)
    (enrolled : Finset ℕ)
    (hseenA : ∀ e ∈ (physicalCall a.1).focus, e.1 ∈ enrolled ∧ e.2 ∈ enrolled)
    (hseenD : ∀ e ∈ (physicalCall d.1).focus, e.1 ∈ enrolled ∧ e.2 ∈ enrolled) :
    ∃ e ∈ faceEdges a.2.1 ∩ (physicalCall a.1).focus,
      ∃ f ∈ faceEdges d.2.1 ∩ (physicalCall d.1).focus,
        (e = f ∧ a.1 ≠ d.1) ∨ (e ≠ f ∧ faceVerts a.2.1 ⊆ enrolled) := by
  obtain ⟨e, he, _⟩ := focus_pivot_unique ha (catalog_mem.mp hca).2
  obtain ⟨f, hf, _⟩ := focus_pivot_unique hd (catalog_mem.mp hcd).2
  refine ⟨e, he, f, hf, ?_⟩
  by_cases h : e = f
  · exact Or.inl ⟨h, fun hcall => hne (Prod.ext hcall (Subtype.ext hkind))⟩
  · have eSeen := hseenA e (Finset.mem_inter.mp he).2
    have fSeen := hseenD f (Finset.mem_inter.mp hf).2
    exact Or.inr ⟨h, two_focus_resources_enroll_face (Finset.mem_inter.mp he).1
      (hkind.symm ▸ (Finset.mem_inter.mp hf).1) h eSeen.1 eSeen.2 fSeen.1 fSeen.2⟩

end

end JSP960.BookSingleSurvival.SeedAndAncestors

module

public import BookJointSurvivalGeometry
@[expose] public section

/-!
# A clean chronological birth and its first extra-edge obstruction

The worked step starts from a prefix in which each enrolled host
adjacency is ordinary. Visiting a true child at a fresh third label adds
its two spokes, not an arbitrary nearby star. The new state has a valid
rank/parent enrollment as used in the shared repeat geometry. Either no
other old neighbor exists and the induced host agreement persists, or
there is an explicit first extra resource from the new label to a known
vertex distinct from its two parents.

Persistence of the clean invariant for an entire instrumented execution
additionally requires analyzing entries at an already enrolled label.
-/

namespace JSP960.BookSingleSurvival.BirthLedger

open TerminalInvariants RemovalProcess
open JSP960.BookJointSurvival

noncomputable section

structure CleanState where
  data : Enrollment
  known : Finset ℕ
  births : ℕ
  rankBound : ∀ z, data.rank z ≤ births
  ordinaryKnown : ∀ e ∈ data.ordinary, e.1 ∈ known ∧ e.2 ∈ known
  extraEmpty : data.extra = ∅

def freshEdges (z a b : Nat) : Finset Edge := {edge z a, edge z b}

/-- Full induced host agreement on the labels reached so far. -/
def HostAgreement (H : Finset Edge) (S : CleanState) : Prop :=
  ∀ x ∈ S.known, ∀ y ∈ S.known, x ≠ y →
    (edge x y ∈ H ↔ edge x y ∈ S.data.ordinary)

private theorem ordinary_edge_known (S : CleanState) {x y : Nat}
    (he : edge x y ∈ S.data.ordinary) : x ∈ S.known ∧ y ∈ S.known := by
  have h := S.ordinaryKnown _ he
  rcases le_total x y with hxy | hyx
  · rw [edge_of_le hxy] at h
    exact h
  · rw [edge_comm x y, edge_of_le hyx] at h
    exact h.symm

private theorem edge_canonical {x y : Nat} (h : x ≠ y) : (edge x y).1 < (edge x y).2 := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · simpa only [edge_of_le hlt.le] using hlt
  · simpa only [edge_comm x y, edge_of_le hlt.le] using hlt

/-- Ordinary birth at a fresh third label. The label's two backward edges
do not depend on whether or how many future candidates are read. -/
def enrollFresh (S : CleanState) (z a b : Nat)
    (hz : z ∉ S.known) (ha : a ∈ S.known) (hb : b ∈ S.known) (hab : a ≠ b) :
    CleanState := by
  let rank := Function.update S.data.rank z (S.births + 1)
  let par := Function.update S.data.parents z ({a,b} : Finset ℕ)
  have hza : z ≠ a := fun he => hz (he.symm ▸ ha)
  have hzb : z ≠ b := fun he => hz (he.symm ▸ hb)
  have h_rank_other (p : Nat) (hp : p ≠ z) : rank p = S.data.rank p :=
    Function.update_of_ne hp _ _
  have h_par_other (p : Nat) (hp : p ≠ z) : par p = S.data.parents p :=
    Function.update_of_ne hp _ _
  have h_rank_z : rank z = S.births + 1 := Function.update_self _ _ _
  have h_par_z : par z = {a,b} := Function.update_self _ _ _
  have hbound (p : Nat) : rank p ≤ S.births + 1 := by
    by_cases he : p = z
    · subst p
      simp [h_rank_z]
    · rw [h_rank_other p he]
      exact (S.rankBound p).trans (Nat.le_succ _)
  have later (p : Nat) (hp : p ≠ z) : rank p < rank z := by
    rw [h_rank_other p hp, h_rank_z]
    exact Nat.lt_succ_of_le (S.rankBound p)
  let E : Enrollment := {
    seed := S.data.seed
    ordinary := S.data.ordinary ∪ freshEdges z a b
    extra := ∅
    rank := rank
    parents := par
    seedOrdinary := fun e he => Finset.mem_union_left _ (S.data.seedOrdinary he)
    disjoint := by simp
    seedInitial := by
      intro e he
      have h0 := S.data.seedInitial e he
      have hK := S.ordinaryKnown e (S.data.seedOrdinary he)
      have h1 : e.1 ≠ z := fun h => hz (h ▸ hK.1)
      have h2 : e.2 ≠ z := fun h => hz (h ▸ hK.2)
      simpa only [h_rank_other e.1 h1, h_rank_other e.2 h2] using h0
    ordinaryCanonical := by
      intro e he
      rcases Finset.mem_union.mp he with h | h
      · exact S.data.ordinaryCanonical e h
      · simp [freshEdges] at h
        rcases h with rfl | rfl
        · exact edge_canonical hza
        · exact edge_canonical hzb
    ordinaryShape := by
      intro x y he
      rcases Finset.mem_union.mp he with h | h
      · have hK := ordinary_edge_known S h
        have hx : x ≠ z := fun h => hz (h ▸ hK.1)
        have hy : y ≠ z := fun h => hz (h ▸ hK.2)
        simpa only [h_rank_other x hx, h_rank_other y hy, h_par_other x hx, h_par_other y hy] using
          S.data.ordinaryShape x y h
      · simp [freshEdges] at h
        rcases h with h | h <;> rcases edge_eq_iff.mp h with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> rw [hx, hy]
        · exact Or.inr (Or.inr ⟨later a hza.symm, by simp [h_par_z]⟩)
        · exact Or.inr (Or.inl ⟨later a hza.symm, by simp [h_par_z]⟩)
        · exact Or.inr (Or.inr ⟨later b hzb.symm, by simp [h_par_z]⟩)
        · exact Or.inr (Or.inl ⟨later b hzb.symm, by simp [h_par_z]⟩)
    uniqueRank := by
      intro x y hx hxy
      by_cases hxe : x = z
      · subst x
        by_cases hy : y = z
        · exact hy.symm
        · exact ((later y hy).ne hxy.symm).elim
      · by_cases hye : y = z
        · subst y
          exact ((later x hxe).ne hxy).elim
        · rw [h_rank_other x hxe, h_rank_other y hye] at hxy
          exact S.data.uniqueRank x y (by simpa only [h_rank_other x hxe] using hx) hxy
    parentBound := by
      intro x
      by_cases he : x = z
      · subst x
        simp [h_par_z, hab]
      · rw [h_par_other x he]
        exact S.data.parentBound x
  }
  refine ⟨E, insert z S.known, S.births + 1, hbound, ?_, rfl⟩
  intro e he
  rcases Finset.mem_union.mp he with h | h
  · obtain ⟨h1, h2⟩ := S.ordinaryKnown _ h
    exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩
  · simp [freshEdges] at h
    rcases h with rfl | rfl
    · rcases le_total z a with h | h
      · rw [edge_of_le h]
        exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ha⟩
      · rw [edge_comm z a, edge_of_le h]
        exact ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_self _ _⟩
    · rcases le_total z b with h | h
      · rw [edge_of_le h]
        exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hb⟩
      · rw [edge_comm z b, edge_of_le h]
        exact ⟨Finset.mem_insert_of_mem hb, Finset.mem_insert_self _ _⟩

theorem enrollFresh_ordinary (S : CleanState) (z a b : Nat)
    (hz : z ∉ S.known) (ha : a ∈ S.known) (hb : b ∈ S.known) (hab : a ≠ b) :
    (enrollFresh S z a b hz ha hb hab).data.ordinary = S.data.ordinary ∪ freshEdges z a b :=
  rfl

/-- The new label's only ordinary edges to old labels are its two actual
backwards spokes. -/
theorem fresh_incidence_iff (S : CleanState) (z a b : Nat)
    (hz : z ∉ S.known) (ha : a ∈ S.known) (hb : b ∈ S.known) (hab : a ≠ b)
    (y : Nat) (hy : y ∈ S.known) :
    edge z y ∈ (enrollFresh S z a b hz ha hb hab).data.ordinary ↔ y = a ∨ y = b := by
  rw [enrollFresh_ordinary, Finset.mem_union]
  have hzOld : edge z y ∉ S.data.ordinary :=
    fun h => hz (ordinary_edge_known S h).1
  simp only [hzOld, false_or, freshEdges, Finset.mem_insert, Finset.mem_singleton, edge_eq_iff]
  have hne : z ≠ y := fun he => hz (he.symm ▸ hy)
  aesop

/-- Exact step dichotomy for a genuine new visit: preserve the clean
induced host or exhibit the extra edge with both its enrollment endpoints. -/
theorem fresh_visit_dichotomy (H : Finset Edge) (S : CleanState)
    (hS : HostAgreement H S) (z a b : Nat)
    (hz : z ∉ S.known) (ha : a ∈ S.known) (hb : b ∈ S.known) (hab : a ≠ b)
    (hza : edge z a ∈ H) (hzb : edge z b ∈ H) :
    HostAgreement H (enrollFresh S z a b hz ha hb hab) ∨
      ∃ y ∈ S.known, edge z y ∈ H ∧
        edge z y ∉ (enrollFresh S z a b hz ha hb hab).data.ordinary := by
  classical
  by_cases hExtra : ∃ y ∈ S.known, edge z y ∈ H ∧
        edge z y ∉ (enrollFresh S z a b hz ha hb hab).data.ordinary
  · exact Or.inr hExtra
  left
  let S' := enrollFresh S z a b hz ha hb hab
  have hnew (y : Nat) (hy : y ∈ S.known) :
      edge z y ∈ H ↔ edge z y ∈ S'.data.ordinary := by
    constructor
    · intro hh
      by_contra hno
      exact hExtra ⟨y, hy, hh, hno⟩
    · intro hh
      rcases (fresh_incidence_iff S z a b hz ha hb hab y hy).mp hh with rfl | rfl
      · exact hza
      · exact hzb
  intro x hx y hy hxy
  change x ∈ insert z S.known at hx
  change y ∈ insert z S.known at hy
  rcases Finset.mem_insert.mp hx with hxz | hxold
  · subst x
    rcases Finset.mem_insert.mp hy with hyz | hyold
    · exact (hxy hyz.symm).elim
    · exact hnew y hyold
  · rcases Finset.mem_insert.mp hy with hyz | hyold
    · subst y
      simpa only [edge_comm x z] using hnew x hxold
    · have hxz : x ≠ z := fun h => hz (h ▸ hxold)
      have hyz : y ≠ z := fun h => hz (h ▸ hyold)
      change edge x y ∈ H ↔ edge x y ∈ (enrollFresh S z a b hz ha hb hab).data.ordinary
      rw [enrollFresh_ordinary, Finset.mem_union, hS x hxold y hyold hxy]
      simp [freshEdges, edge_eq_iff, hxz, hyz]

end

end JSP960.BookSingleSurvival.BirthLedger

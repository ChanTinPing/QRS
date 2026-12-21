module

public import TrueFourCycleCrossColourPivot
@[expose] public section

/-! Registration roots include the physical extra itself. This version
does not assume later births all pivot on ordinary resources:
descendants of an extra remain in its attached forest until another
exceptional physical type is used. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

def registryRoots {m : ℕ} (L : BirthLog m) : Finset Edge := L.seed ∪ L.extra

theorem registry_root_iff_outsideRoot {m : ℕ} (L : BirthLog m) (e : Edge) :
    e ∈ registryRoots L ↔ L.asResourceForest.outsideRoot ∅ e := by
  classical
  unfold registryRoots
  constructor
  · intro he
    have hNode : e ∈ L.asResourceForest.nodes := by
      rcases Finset.mem_union.mp he with hs | hx
      · exact L.ordinaryWithin (Finset.mem_union_left _ hs)
      · exact (Finset.mem_sdiff.mp hx).1
    have hNo : L.resourceParent e = none := by
      rcases Finset.mem_union.mp he with hs | hx
      · exact seed_resource_parent_none L hs
      · have hH : ¬ ∃ p : Fin m × Bool, edge (L.label p.1) (L.parent p.1 p.2) = e := by
          rintro ⟨⟨i,b⟩,rfl⟩
          exact (Finset.mem_sdiff.mp hx).2 (bornResource_ordinary L i b)
        simp [BirthLog.resourceParent,hH]
    refine ⟨hNode,Finset.not_mem_empty _,?_⟩
    intro a ha
    have hP : L.resourceParent e = some a := ha.2.2.2.2
    rw [hNo] at hP
    cases hP
  · intro h
    have he : e ∈ L.ordinary ∪ L.extra := by
      rw [L.enrolled_partition]
      exact h.1
    rcases Finset.mem_union.mp he with hO | hX
    · rcases ordinary_is_seed_or_birth L hO with hs | ⟨i,b,rfl⟩
      · exact Finset.mem_union_left _ hs
      · exfalso
        have hP := L.resourceParent_birth i b
        have hChild : bornResource L i b ∈ L.asResourceForest.nodes := h.1
        have hPar : pivotResource L i ∈ L.asResourceForest.nodes :=
          L.asResourceForest.closed _ hChild _ hP
        exact h.2.2 (pivotResource L i)
          ⟨hChild,hPar,Finset.not_mem_empty _,Finset.not_mem_empty _,hP⟩
    · exact Finset.mem_union_right _ hX

def registryAncestor {m : ℕ} (L : BirthLog m) (e root : Edge) : Prop :=
  root ∈ registryRoots L ∧ e ∈ L.asResourceForest.outsideBasin ∅ root

theorem registryAncestor_exists {m : ℕ} (L : BirthLog m) {e : Edge}
    (he : e ∈ L.asResourceForest.nodes) : ∃ root, registryAncestor L e root := by
  obtain ⟨root,hr,hB⟩ := L.asResourceForest.outside_root_exists ∅ e he (Finset.not_mem_empty _)
  exact ⟨root,(registry_root_iff_outsideRoot L root).mpr hr,hB⟩

theorem registryAncestor_unique {m : ℕ} (L : BirthLog m) {e a b : Edge}
    (ha : registryAncestor L e a) (hb : registryAncestor L e b) : a = b :=
  L.asResourceForest.outside_root_unique_path _
    ((registry_root_iff_outsideRoot L a).mp ha.1) ((registry_root_iff_outsideRoot L b).mp hb.1)
    ha.2.2.2 hb.2.2.2

theorem registryAncestor_ordinary_birth_face {m : ℕ} (L : BirthLog m) {T : Offer}
    (h : L.asEnrollment.birthFace T) :
    ∃ a, ∀ e ∈ faceEdges T, registryAncestor L e a := by
  obtain ⟨i,hI⟩ := L.birthFace_index h
  have hP (b : Bool) : L.resourceParent (bornResource L i b) = some (pivotResource L i) :=
    L.resourceParent_birth i b
  have hC (b : Bool) : bornResource L i b ∈ L.asResourceForest.nodes :=
    L.ordinaryWithin (bornResource_ordinary L i b)
  have hPar : pivotResource L i ∈ L.asResourceForest.nodes :=
    L.asResourceForest.closed _ (hC false) _ (hP false)
  obtain ⟨a,ha⟩ := registryAncestor_exists L hPar
  have hb (b : Bool) : registryAncestor L (bornResource L i b) a :=
    ⟨ha.1,hC b,Finset.not_mem_empty _,ha.2.2.2.head
      ⟨hC b,hPar,Finset.not_mem_empty _,Finset.not_mem_empty _,hP b⟩⟩
  refine ⟨a,fun e he => ?_⟩
  rw [L.birthFace_edges _ hI] at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact ha
  · exact hb false
  · exact hb true

/-- An admitted call crossing two registration basins must be
exceptional, even after births from the extra are allowed. With only
one extra its physical face necessarily contains that same edge. -/
theorem one_extra_basin_crossing_contains_actual_extra {m : ℕ} (L : BirthLog m)
    {T : Offer} (hA : L.asEnrollment.admitted T) (x : Edge) (hOne : L.extra ⊆ {x})
    {e f a b : Edge} (he : e ∈ faceEdges T) (hf : f ∈ faceEdges T)
    (hea : registryAncestor L e a) (hfb : registryAncestor L f b) (hab : a ≠ b) :
    x ∈ faceEdges T ∧ x ∈ L.extra := by
  have hn : ¬ L.asEnrollment.birthFace T := by
    intro h
    obtain ⟨q,hQ⟩ := registryAncestor_ordinary_birth_face L h
    exact hab ((registryAncestor_unique L hea (hQ e he)).trans
      (registryAncestor_unique L hfb (hQ f hf)).symm)
  obtain ⟨y,hy,hX⟩ := exceptional_has_extra hA hn
  have heq : y = x := Finset.mem_singleton.mp (hOne hX)
  exact ⟨heq ▸ hy,heq ▸ hX⟩

end
end JSP960.TrueFourCycle


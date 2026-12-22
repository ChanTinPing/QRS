module

public import CriticalQuerySeededReferenceDiscovery
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem seeded_reference_positive_next (R : Finset V) (s : RefFIFOState V) (x : Finset V→Bool) (e : Finset V)
    (hQ : (seededReferenceFIFO R).query s=some e) (hx : x e=true) :
    e.card=2 ∧ e⊆((seededReferenceFIFO R).next x s).found := by
  change refBirthOnlyQuery (R.card+1) s=some e at hQ
  unfold refBirthOnlyQuery at hQ
  split at hQ
  · contradiction
  · rename_i hCap
    split at hQ
    · rename_i v u t hS
      split at hQ
      · rename_i hD
        have hEq := Option.some.inj hQ
        subst e
        have hne : v≠u := fun hh=>hD.2 (hh ▸ hD.1)
        refine ⟨card_pair hne,?_⟩
        simp only [seededReferenceFIFO,referenceBirthOnlyFIFO,AnchoredExposure.next,refBirthOnlyQuery,
          refFIFOUpdate,hCap,hS,hD,ite_false,ite_true,Option.elim,hx,true_and,not_false_eq_true]
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact mem_insert_of_mem hD.1
        · exact mem_insert.mpr (Or.inl (mem_singleton.mp hj))
      · contradiction
    · contradiction

theorem seeded_reference_positive_edge_discovered (R : Finset V) (s : RefFIFOState V)
    (x : Finset V→Bool) (n : ℕ) (e : Finset V)
    (h : (e,true)∈(seededReferenceFIFO R).readTrace x n s) :
    e.card=2 ∧ e⊆((seededReferenceFIFO R).run x n s).found := by
  let F := seededReferenceFIFO R
  induction n generalizing s with
  | zero => simp [AnchoredExposure.readTrace] at h
  | succ n ih =>
    change (e,true)∈F.readTrace x (n+1) s at h
    cases hQ : F.query s with
    | none => exact ih (F.next x s) (by simpa only [AnchoredExposure.readTrace,hQ,Option.elim] using h)
    | some j =>
      simp only [AnchoredExposure.readTrace,hQ,Option.elim,List.mem_cons] at h
      rcases h with he|hr
      · have hEq : e=j := congrArg Prod.fst he
        subst e
        have hx : x j=true := (congrArg Prod.snd he).symm
        have hh := seeded_reference_positive_next R s x j hQ hx
        exact ⟨hh.1,hh.2.trans (F.discovered_mono x n (F.next x s))⟩
      · exact ih (F.next x s) hr

theorem seeded_reference_induced_edges_exact (R : Finset V) (roots : List V)
    (hRoots : roots.toFinset⊆R) (hND : roots.Nodup) (gate : RefFIFOState V→Prop)
    (i : ℕ) (x : Finset V→Bool) (Z : Finset (Finset V))
    (hZ : ∀ e∈Z,e.card=2 ∧ e⊆roots.toFinset)
    (hNo : ∀ e∈seededReferenceUnreadEdges R roots gate i x Z,x e=false) :
    seededReferenceInducedEdges R roots gate i x=
      Z.filter (fun e=>x e=true)∪seededReferenceParentSet R roots gate x i := by
  apply le_antisymm
  · intro e he
    have hB := (mem_filter.mp he).2
    have h := seeded_reference_induced_edges_certified R roots hRoots hND gate i x Z hNo he
    exact (mem_union.mp h).elim (fun hz=>mem_union_left _ (mem_filter.mpr ⟨hz,hB⟩)) (mem_union_right _)
  · intro e he
    apply mem_filter.mpr
    rcases mem_union.mp he with hz|hPar
    · obtain ⟨hz,hb⟩ := mem_filter.mp hz
      obtain ⟨hC,hS⟩ := hZ e hz
      have hSub : roots.toFinset⊆(seededReferenceState R roots gate x i).found :=
        (seededReferenceFIFO R).discovered_mono x _ (seededReferenceStart roots)
      exact ⟨mem_powersetCard.mpr ⟨hS.trans hSub,hC⟩,hb⟩
    · have ht := (seeded_reference_positive_exact_parent R roots hRoots hND gate x i e).mpr hPar
      have hh := seeded_reference_positive_edge_discovered R (seededReferenceStart roots) x
        (seededReferenceTime R roots gate x i) e ht
      exact ⟨mem_powersetCard.mpr ⟨hh.2,hh.1⟩,
        (seededReferenceFIFO R).trace_sound x _ _ _ _ ht⟩

#print axioms seeded_reference_induced_edges_exact
end
end JSP960.CriticalQuery.FixedSample

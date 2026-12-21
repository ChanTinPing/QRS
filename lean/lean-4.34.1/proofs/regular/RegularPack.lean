module

public import RegularExcess
@[expose] public section

/-! Disjoint circuits form a compatible prescription. Conversely every
selection not using the maximum number of vertices has strict excess. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit


variable {n d : ℕ}
local notation "Pattern" => Pins (socket n d)

private theorem endpoint_vertex {P : Pattern} {a : socket n d}
    (h : a ∈ endpoints P.toList) : a.1 ∈ vertices P := by
  obtain ⟨e,he,ha⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact mem_union_left _ (mem_image_of_mem _ (mem_toList.mp he))
  · exact mem_union_right _ (mem_image_of_mem _ (mem_toList.mp he))

private theorem edges_apart {P Q : Pattern} (h : Disjoint (vertices P) (vertices Q)) :
    Disjoint P Q := by
  refine disjoint_left.mpr fun e hp hq => disjoint_left.mp h
    (show e.1.1 ∈ vertices P from ?_) ?_
  · exact mem_union_left _ (mem_image_of_mem _ hp)
  · exact mem_union_left _ (mem_image_of_mem _ hq)

theorem endpoints_union {P Q : Pattern} (hp : (endpoints P.toList).Nodup)
    (hq : (endpoints Q.toList).Nodup) (h : Disjoint (vertices P) (vertices Q)) :
    (endpoints (P ∪ Q).toList).Nodup := by
  have ha := P.nodup_toList.append Q.nodup_toList
    (fun _ hx hy => disjoint_left.mp (edges_apart h) (mem_toList.mp hx) (mem_toList.mp hy))
  have he := List.toFinset_toList ha
  rw [List.toFinset_append, toList_toFinset, toList_toFinset] at he
  have perm : (endpoints (P ∪ Q).toList).Perm (endpoints P.toList ++ endpoints Q.toList) := by
    unfold endpoints
    rw [← List.flatMap_append]
    exact he.flatMap_right _
  exact perm.nodup_iff.mpr (hp.append hq fun _ hx hy =>
    disjoint_left.mp h (endpoint_vertex hx) (endpoint_vertex hy))

private theorem packed (s : Finset Pattern) (h : ∀ P ∈ s, Circuit P)
    (hd : (s : Set Pattern).PairwiseDisjoint vertices) :
    (endpoints (s.biUnion id).toList).Nodup := by
  induction s using Finset.induction_on with
  | empty => simp [endpoints]
  | @insert P s hn ih =>
    rw [biUnion_insert, id_eq]
    refine endpoints_union (h P (mem_insert_self _ _)).pins
      (ih (fun Q hQ => h Q (mem_insert_of_mem hQ)) (fun _ hx _ hy =>
        hd (mem_insert_of_mem hx) (mem_insert_of_mem hy))) ?_
    have aux (Q : Pattern) (hq : Q ∈ s) : Disjoint (vertices P) (vertices Q) :=
      hd (mem_insert_self _ _) (mem_insert_of_mem hq) (by rintro rfl; contradiction)
    refine disjoint_left.mpr fun v hv hv' => ?_
    rcases mem_union.mp hv' with hv' | hv'
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hv'
      obtain ⟨Q,hq,hE⟩ := mem_biUnion.mp he
      exact disjoint_left.mp (aux Q hq) hv (mem_union_left _ (mem_image_of_mem _ hE))
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hv'
      obtain ⟨Q,hq,hE⟩ := mem_biUnion.mp he
      exact disjoint_left.mp (aux Q hq) hv (mem_union_right _ (mem_image_of_mem _ hE))

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem flatten (A : Families I n d) : (univ.biUnion A).biUnion id = bundle A := by
  ext e
  simp only [mem_biUnion, mem_univ, true_and, bundle]
  grind

omit [DecidableEq I] in
private theorem circuit_selection (A : Families I n d) (L k : I → ℕ)
    (hc : ∀ i, ∀ P ∈ A i, Circuit P ∧ P.card = L i)
    (hd : Function.Injective L) (hk : ∀ i, (A i).card = k i) :
    (bundle A).card ≤ totalSize L k ∧
    ((bundle A).card ≤ (vertices (bundle A)).card →
      (bundle A).card = totalSize L k ∧ (endpoints (bundle A).toList).Nodup) := by
  let s := univ.biUnion A
  have hr : ∀ P ∈ s, Circuit P := by
    intro P hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact (hc i P hi).1
  have dis : (Set.univ : Set I).PairwiseDisjoint A := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun P hi hj => hij (hd
      ((hc i P hi).2.symm.trans (hc j P hj).2))
  have sum : ∑ P ∈ s, (id P).card = totalSize L k := by
    unfold s totalSize
    rw [sum_biUnion (by simpa using dis : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint A)]
    refine sum_congr rfl fun i _ => ?_
    simp only [id_eq]
    rw [sum_congr rfl (fun P hp => (hc i P hp).2),sum_const,smul_eq_mul,hk,mul_comm]
  rw [← flatten]
  refine ⟨card_biUnion_le.trans_eq sum,fun h => ?_⟩
  have hdis := circuit_disjoint s hr h
  have he : (s : Set Pattern).PairwiseDisjoint id :=
    fun _ ha _ hb hne => edges_apart (hdis ha hb hne)
  exact ⟨(card_biUnion he).trans sum, packed s hr hdis⟩

theorem maximal_shape (C : (n : ℕ) → Families I n d) (L k : I → ℕ)
    (hc : ∀ i, ∀ P ∈ C n i, Circuit P ∧ P.card = L i) (hd : Function.Injective L) :
    maximal (C n) L k ⊆ compatible C k n ∧
    (∀ A ∈ maximal (C n) L k, (bundle A).card = totalSize L k) ∧
    (∀ A ∈ compatible C k n \ maximal (C n) L k, (vertices (bundle A)).card < (bundle A).card ∧
      (bundle A).card ≤ totalSize L k) := by
  have H (A : Families I n d) (hA : A ∈ selections C k n) :=
    circuit_selection A L k
      (fun i P hp => hc i P ((mem_powersetCard.mp (Fintype.mem_piFinset.mp hA i)).1 hp))
      hd (fun i => (mem_powersetCard.mp (Fintype.mem_piFinset.mp hA i)).2)
  have G (A : Families I n d) (ha : A ∈ maximal (C n) L k) :
      (bundle A).card = totalSize L k ∧ (endpoints (bundle A).toList).Nodup := by
    obtain ⟨h,hv⟩ := mem_filter.mp ha
    exact (H A h).2 ((H A h).1.trans_eq hv.symm)
  refine ⟨fun A ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(G A ha).2⟩,
    fun A ha => (G A ha).1,fun A ha => ?_⟩
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha
  have hs := (mem_filter.mp h₁).1
  refine ⟨lt_of_not_ge fun hv => ?_, (H A hs).1⟩
  have he := ((H A hs).2 hv).1
  have hb : (vertices (bundle A)).card ≤ (bundle A).card := by
    rw [← flatten]
    apply circuit_excess
    intro P hP
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hP
    exact (hc i P ((mem_powersetCard.mp (Fintype.mem_piFinset.mp hs i)).1 hi)).1
  exact h₂ (mem_filter.mpr ⟨hs,(le_antisymm hb hv).trans he⟩)

#print axioms maximal_shape
end Response.Regular.PairingLimit

module

public import CriticalQueryTrueResidualForestNativeCorePlantedNoExtraCount
@[expose] public section

/-! In a triangle-free planted FIFO, the only unread non-parent edge
at the birth of a site joins it to a different old active site.
Earlier processed vertices cannot touch a retained unseen site. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
def forestPlantedSurplusSites (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) :
    Finset V :=
  match T.state.queue.current with
  | []=>∅
  | x::_=>(oldActive T.state).erase x |>.biUnion
      (fun y=>hostHits G x (hostHits G y T.state.unseen))

omit [Fintype V] in
def forestPlantedSurplusAnswer (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (a : Arrival (V:=V)) : Prop :=
  match a with
  | some (.inl H)=> ¬Disjoint H (forestPlantedSurplusSites G T)
  | _=>False

omit [Fintype V] in
theorem forest_planted_surplus_sites_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) {x : V} {l : List V} (hx : T.state.queue.current=x::l)
    (z : V) :
    z∈forestPlantedSurplusSites G T ↔
      z∈T.state.unseen ∧ G.Adj x z ∧
        ∃ y∈oldActive T.state,y≠x∧G.Adj y z := by
  unfold forestPlantedSurplusSites
  rw [hx]
  simp only [mem_biUnion,mem_erase,hostHits,mem_filter]
  tauto

theorem forest_planted_actual_surplus_sites_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (b : ℕ)
    (hB : ∀ x y,x≠y→(hostHits G x (neighbors G y)).card≤b) :
    (forestPlantedSurplusSites G T).card≤(oldActive T.state).card*b := by
  cases he : T.state.queue.current with
  | nil => simp [forestPlantedSurplusSites,he]
  | cons x old =>
    unfold forestPlantedSurplusSites
    rw [he]
    calc
      _ ≤ ∑ y∈(oldActive T.state).erase x,(hostHits G x (hostHits G y T.state.unseen)).card :=
        card_biUnion_le
      _ ≤ ∑ _y∈(oldActive T.state).erase x,b := by
        apply sum_le_sum
        intro y hy
        have hs : hostHits G y T.state.unseen⊆neighbors G y :=
          filter_subset_filter _ (subset_univ _)
        exact (card_le_card (filter_subset_filter _ hs)).trans (hB x y (ne_of_mem_erase hy).symm)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_erase_le)

omit [Fintype V] in
theorem forest_planted_surplus_batch_exact
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : NoTriangle G)
    (S : Finset V) (T : CanonicalCursor V) (hI : liveInvariant G S T.state)
    (x : V) (l : List V) (hx : T.state.queue.current=x::l)
    (hNo : ¬forestPlantedSurplusAnswer G T (some (.inl (children G x T.state.unseen S)))) :
    let B := children G x T.state.unseen S
    let A := T.state.processed∪oldActive T.state
    literalInducedPairs G (A∪B)=
      literalInducedPairs G A∪symmetrizeOrderedPairs (forestPlantedPhysicalParentRow x B) := by
  intro B A
  have hxA : x∈A := by
    apply mem_union_right
    simp [oldActive,active,hx]
  have hUn (z : V) (hz : z∈B) : z∈T.state.unseen ∧ G.Adj x z ∧ z∈S := by
    obtain ⟨hS,hG⟩ := mem_inter.mp hz
    obtain ⟨hU,hAdj⟩ := mem_filter.mp hG
    exact ⟨hU,hAdj,hS⟩
  have hCross (u v : V) (hu : u∈A) (hv : v∈B) (hAdj : G.Adj u v) : u=x := by
    obtain ⟨hUn,hxv,hSv⟩:=hUn v hv
    rcases mem_union.mp hu with hu|hu
    · exact (hI.2.2.2.2.2.2.1 u hu v (mem_inter.mpr ⟨hSv,hUn⟩) hAdj).elim
    · by_contra! hux
      have hs := (forest_planted_surplus_sites_iff G T hx v).mpr ⟨hUn,hxv,u,hu,hux,hAdj⟩
      have hD : Disjoint B (forestPlantedSurplusSites G T) := by
        exact not_not.mp hNo
      exact disjoint_left.mp hD hv hs
  ext p
  obtain ⟨u,v⟩ := p
  simp only [literalInducedPairs,mem_filter,mem_product,mem_union,Prod.fst,Prod.snd]
  constructor
  · rintro ⟨⟨hu,hv⟩,hAdj⟩
    rcases hu with hu|hu <;> rcases hv with hv|hv
    · exact Or.inl ⟨⟨hu,hv⟩,hAdj⟩
    · right
      obtain rfl := hCross u v hu hv hAdj
      exact mem_union_left _ (mem_image.mpr ⟨v,hv,rfl⟩)
    · right
      obtain rfl := hCross v u hv hu hAdj.symm
      exact mem_union_right _ (mem_image.mpr ⟨(v,u),mem_image.mpr ⟨u,hu,rfl⟩,rfl⟩)
    · exact (hTF x u v (hUn u hu).2.1 (hUn v hv).2.1 hAdj).elim
  · rintro (⟨⟨hu,hv⟩,hAdj⟩|h)
    · exact ⟨⟨Or.inl hu,Or.inl hv⟩,hAdj⟩
    · rcases mem_union.mp h with he|he
      · obtain ⟨w,hw,hp⟩ := mem_image.mp he
        cases hp
        exact ⟨⟨Or.inl hxA,Or.inr hw⟩,(hUn _ hw).2.1⟩
      · obtain ⟨p,hp,he⟩ := mem_image.mp he
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
        cases he
        exact ⟨⟨Or.inr hw,Or.inl hxA⟩,(hUn w hw).2.1.symm⟩

#print axioms forest_planted_actual_surplus_sites_bound
#print axioms forest_planted_surplus_batch_exact
end
end JSP960.CriticalQuery.FixedSample

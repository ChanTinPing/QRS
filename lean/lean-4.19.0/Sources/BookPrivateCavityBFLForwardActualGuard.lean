module

public import BookPrivateCavityBFLForwardHost
public import BookSingleSurvivalAllPairPool
public import RemovalTerminalLawEarlyTrackingSpread
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookSingleSurvival.AllPairPool

theorem bflHostNeighbors_card_degree {N : ℕ} (g : Graph) (u : Fin N)
    (hNodup : g.Nodup)
    (hg : ∀ e ∈ g, e.1 < e.2 ∧ e.2 < N) :
    (bflHostNeighbors g u).card = degree g u.val := by
  classical
  let U := Finset.range N
  let C := seedNeighborSet g.toFinset U u.val
  have hmem (x : Fin N) : x ∈ bflHostNeighbors g u ↔ x.val ∈ C := by
    simp [bflHostNeighbors, C, seedNeighborSet,U,x.isLt]
  have hCard : (bflHostNeighbors g u).card = C.card := by
    apply Finset.card_bij (fun x _ => x.val)
    · exact fun x hx => (hmem x).mp hx
    · exact fun _ _ _ _ h => Fin.ext h
    · intro y hy
      have hyN : y < N := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      exact ⟨⟨y,hyN⟩,(hmem ⟨y,hyN⟩).mpr hy,rfl⟩
  rw [hCard, seedNeighborSet_card_incidence]
  · have h : g.toFinset.filter (fun e => e.1=u.val ∨ e.2=u.val) =
        (g.filter (incident u.val)).toFinset := by
      ext e
      simp only [Finset.mem_filter,List.mem_toFinset,List.mem_filter,incident,Bool.or_eq_true,decide_eq_true_eq]
      constructor <;> rintro ⟨he,ha | ha⟩
      · exact ⟨he,Or.inl ha.symm⟩
      · exact ⟨he,Or.inr ha.symm⟩
      · exact ⟨he,Or.inl ha.symm⟩
      · exact ⟨he,Or.inr ha.symm⟩
    rw [h, List.toFinset_card_of_nodup (List.Nodup.filter _ hNodup)]
    exact (List.countP_eq_length_filter).symm
  · intro e he
    obtain ⟨hd,hM⟩ := hg e (List.mem_toFinset.mp he)
    exact ⟨hd,Finset.mem_range.mpr (hd.trans hM),Finset.mem_range.mpr hM⟩

theorem bflHostNeighbors_inter_card_wedges {N : ℕ} (g : Graph) (u v : Fin N)
    (huv : u ≠ v) (T : Finset Offer)
    (hT : ∀ t, t ∈ T ↔ faceVerts t ⊆ Finset.range N)
    (hg : ∀ e ∈ g, e.1 < e.2) :
    (bflHostNeighbors g u ∩ bflHostNeighbors g v).card =
      (allPairWedges T g (canonicalEdge u.val v.val)).card := by
  classical
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have h := allPairWedges_card_eq_commonNeighbors T (Finset.range N) hT
    (Finset.mem_range.mpr u.isLt) (Finset.mem_range.mpr v.isLt) hne g
  rw [show canonicalEdge u.val v.val = edge u.val v.val by rfl,h]
  let C := JSP960.CodegreeMomentAssembly.commonNeighbors (Finset.range N) {u.val,v.val}
    (fun a b => canonicalEdge a b ∈ g)
  change (bflHostNeighbors g u ∩ bflHostNeighbors g v).card = C.card
  have hmem (x : Fin N) : x ∈ bflHostNeighbors g u ∩ bflHostNeighbors g v ↔ x.val ∈ C := by
    simp only [bflHostNeighbors,C,JSP960.CodegreeMomentAssembly.commonNeighbors,
      Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_range,x.isLt,
      Finset.mem_insert,Finset.mem_singleton,not_or]
    have hD (a : ℕ) (ha : canonicalEdge a x.val ∈ g) : x.val ≠ a := by
      intro eq
      rw [eq] at ha
      have hB := hg _ ha
      simp [canonicalEdge] at hB
    constructor
    · rintro ⟨ha,hb⟩
      refine ⟨⟨hD _ ha,hD _ hb⟩,?_⟩
      intro z hz
      rcases hz with rfl | rfl <;> assumption
    · rintro ⟨_,h⟩
      exact ⟨h _ (Or.inl rfl),h _ (Or.inr rfl)⟩
  apply Finset.card_bij (fun x _ => x.val)
  · exact fun x hx => (hmem x).mp hx
  · exact fun _ _ _ _ h => Fin.ext h
  · intro y hy
    have hyN : y < N := by
      simp only [C,JSP960.CodegreeMomentAssembly.commonNeighbors,Finset.mem_filter,Finset.mem_range] at hy
      exact hy.1
    exact ⟨⟨y,hyN⟩,(hmem ⟨y,hyN⟩).mpr hy,rfl⟩

theorem bflHostBounds_of_actual_prefix {N : ℕ} (g : Graph)
    (hNodup : g.Nodup) (hg : ∀ e ∈ g, e.1 < e.2 ∧ e.2 < N)
    (T : Finset Offer) (hT : ∀ t, t ∈ T ↔ faceVerts t ⊆ Finset.range N)
    {dl du cl cu : ℕ}
    (hD : ∀ u : Fin N, dl ≤ degree g u.val ∧ degree g u.val ≤ du)
    (hC : ∀ u v : Fin N, u ≠ v →
      cl ≤ (allPairWedges T g (canonicalEdge u.val v.val)).card ∧
      (allPairWedges T g (canonicalEdge u.val v.val)).card ≤ cu) :
    BFLForwardHostBounds (N:=N) g dl du cl cu := by
  constructor
  · intro u
    rw [bflHostNeighbors_card_degree g u hNodup hg]
    exact hD u
  · intro u v hne
    rw [bflHostNeighbors_inter_card_wedges g u v hne T hT (fun e he => (hg e he).1)]
    exact hC u v hne

end JSP960.BookPrivateCavity


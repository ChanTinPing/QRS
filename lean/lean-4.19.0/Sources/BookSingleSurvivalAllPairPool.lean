import BookSingleSurvivalGatedMoment

/-! # The actual BFL all-pair wedge coordinate is the cutoff pool -/
namespace JSP960.BookSingleSurvival.AllPairPool
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw JSP960.BookJointSurvival
open JSP960.CodegreeMomentAssembly PrefixCompletion GatedMoment
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem offer_exists_on_three (u v x : ℕ)
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) :
    ∃ t : Offer, faceVerts t = {u,v,x} := by
  by_cases a : u < v
  · by_cases b : x < u
    · exact ⟨⟨x,u,v,b,a⟩,by ext y; simp [or_comm,or_left_comm]⟩
    · by_cases c : x < v
      · exact ⟨⟨u,x,v,by omega,c⟩,by ext y; simp [or_comm,or_left_comm]⟩
      · exact ⟨⟨u,v,x,a,by omega⟩,rfl⟩
  · by_cases b : x < v
    · exact ⟨⟨x,v,u,b,by omega⟩,by ext y; simp [or_comm,or_left_comm]⟩
    · by_cases c : x < u
      · exact ⟨⟨v,x,u,by omega,c⟩,by ext y; simp [or_comm,or_left_comm]⟩
      · exact ⟨⟨v,u,x,by omega,by omega⟩,by ext y; simp [or_comm,or_left_comm]⟩

theorem face_edges_three (t : Offer) (u v x : ℕ)
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v)
    (h : faceVerts t = {u,v,x}) :
    faceEdges t = {edge u v,edge u x,edge v x} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · show _ ⊆ _
    intro e he
    exact Finset.mem_insert.mp he |>.elim
      (fun he => he ▸ edge_mem_faceEdges_iff.mpr ⟨h.symm ▸ (by simp),h.symm ▸ (by simp),huv⟩)
      (fun he => (Finset.mem_insert.mp he).elim
        (fun he => he ▸ edge_mem_faceEdges_iff.mpr ⟨h.symm ▸ (by simp),h.symm ▸ (by simp),hxu.symm⟩)
        (fun he => (Finset.mem_singleton.mp he) ▸ edge_mem_faceEdges_iff.mpr
          ⟨h.symm ▸ (by simp),h.symm ▸ (by simp),hxv.symm⟩))
  · rw [faceEdges_card]
    have e₁ : edge u v ≠ edge u x := fun h => by rcases edge_eq_iff.mp h with h|h <;> omega
    have e₂ : edge u v ≠ edge v x := fun h => by rcases edge_eq_iff.mp h with h|h <;> omega
    have e₃ : edge u x ≠ edge v x := fun h => by rcases edge_eq_iff.mp h with h|h <;> omega
    simp [e₁,e₂,e₃,Finset.card_insert_of_not_mem]

theorem allPair_mem_at_face (T : Finset Offer) (G : Graph) (t : Offer) (u v x : ℕ)
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v)
    (h : faceVerts t = {u,v,x}) :
    t ∈ allPairWedges T G (edge u v) ↔ t ∈ T ∧ edge u x ∈ G ∧ edge v x ∈ G := by
  classical
  let e := edge u v
  have fe := face_edges_three t u v x huv hxu hxv h
  have memE : e ∈ t.edges := by rw [←mem_faceEdges,fe]; simp [e]
  have W := wedge_arms t e memE
  have h₁ : edge u x ≠ e := fun h => by dsimp [e] at h; rcases edge_eq_iff.mp h with h|h <;> omega
  have h₂ : edge v x ≠ e := fun h => by dsimp [e] at h; rcases edge_eq_iff.mp h with h|h <;> omega
  have h₃ : edge u x ≠ edge v x := fun h => by rcases edge_eq_iff.mp h with h|h <;> omega
  have aux (z : Edge) (hz : z ∈ t.edges.toFinset) (hNe : z ≠ e) :
      z = wedgeArm₁ e t ∨ z = wedgeArm₂ e t := by
    rw [W.1] at hz
    simpa only [Finset.mem_insert,Finset.mem_singleton,hNe,false_or] using hz
  have hleft := aux (edge u x) (by change edge u x ∈ faceEdges t; rw [fe]; simp) h₁
  have hright := aux (edge v x) (by change edge v x ∈ faceEdges t; rw [fe]; simp) h₂
  have hann : (wedgeArm₁ e t = edge u x ∧ wedgeArm₂ e t = edge v x) ∨
      (wedgeArm₁ e t = edge v x ∧ wedgeArm₂ e t = edge u x) := by
    rcases hleft with hL|hL <;> rcases hright with hR|hR
    · exact (h₃ (hL.trans hR.symm)).elim
    · exact Or.inl ⟨hL.symm,hR.symm⟩
    · exact Or.inr ⟨hR.symm,hL.symm⟩
    · exact (h₃ (hL.trans hR.symm)).elim
  change t ∈ allPairWedges T G e ↔ _
  simp only [allPairWedges,Finset.mem_filter,memE,true_and]
  rcases hann with h|h <;> simp [h.1,h.2,and_comm]

/-- The all-pair observable in the actual prefix tracking hierarchy
is the cardinality of the ordinary fixed-anchor tip pool, with no
requirement that the anchor edge itself be live. -/
theorem allPairWedges_card_eq_commonNeighbors
    (T : Finset Offer) (U : Finset ℕ)
    (hT : ∀ t, t ∈ T ↔ faceVerts t ⊆ U)
    {u v : ℕ} (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) (G : Graph) :
    (allPairWedges T G (edge u v)).card =
      (commonNeighbors U {u,v} (fun a b => edge a b ∈ G)).card := by
  classical
  let C := commonNeighbors U {u,v} (fun a b => edge a b ∈ G)
  have hC (x : ℕ) : x ∈ C ↔ x ∈ U ∧ x ≠ u ∧ x ≠ v ∧ edge u x ∈ G ∧ edge v x ∈ G := by
    simp [C,commonNeighbors,Finset.forall_mem_insert,and_assoc]
  let f (x : ℕ) (hx : x ∈ C) := Classical.choose
    (offer_exists_on_three u v x huv ((hC x).mp hx).2.1 ((hC x).mp hx).2.2.1)
  have hF (x : ℕ) (hx : x ∈ C) : faceVerts (f x hx) = {u,v,x} :=
    Classical.choose_spec (offer_exists_on_three u v x huv ((hC x).mp hx).2.1 ((hC x).mp hx).2.2.1)
  have hTarget (x : ℕ) (hx : x ∈ C) : f x hx ∈ allPairWedges T G (edge u v) := by
    have hh := (hC x).mp hx
    apply (allPair_mem_at_face T G (f x hx) u v x huv hh.2.1 hh.2.2.1 (hF x hx)).mpr
    refine ⟨(hT _).mpr ?_,hh.2.2.2⟩
    rw [hF x hx]
    simpa [Finset.insert_subset_iff,hu,hv] using hh.1
  symm
  apply Finset.card_bij f hTarget
  · intro x hx y hy hxy
    have hh : ({u,v,x} : Finset ℕ) = {u,v,y} := by rw [←hF x hx,←hF y hy,hxy]
    have hm : x ∈ ({u,v,y} : Finset ℕ) := hh ▸ (by simp)
    simpa [((hC x).mp hx).2.1,((hC x).mp hx).2.2.1] using hm
  · intro t ht
    have hAll := Finset.mem_filter.mp ht
    have hUV := edge_mem_faceEdges_iff.mp (mem_faceEdges.mpr hAll.2.1)
    have hSub : ({u,v} : Finset ℕ) ⊆ faceVerts t := by simp [Finset.insert_subset_iff,hUV]
    have hh : ((faceVerts t) \ ({u,v} : Finset ℕ)).card = 1 := by
      rw [Finset.card_sdiff hSub,faceVerts_card]; simp [huv]
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hh
    have hFace : faceVerts t = {u,v,x} := by
      rw [←Finset.sdiff_union_of_subset hSub,hx]
      ext j
      simp [or_comm,or_left_comm,eq_comm]
    have hx' : x ∈ faceVerts t \ ({u,v} : Finset ℕ) := hx.symm ▸ (by simp)
    have hk := Finset.mem_sdiff.mp hx'
    have hxu : x ≠ u := fun he => hk.2 (by simp [he])
    have hxv : x ≠ v := fun he => hk.2 (by simp [he])
    have ha := (allPair_mem_at_face T G t u v x huv hxu hxv hFace).mp ht
    have hxC : x ∈ C := (hC x).mpr ⟨(hT t).mp ha.1 hk.1,hxu,hxv,ha.2⟩
    exact ⟨x,hxC,offer_eq_of_verts_eq ((hF x hxC).trans hFace.symm)⟩

end
end JSP960.BookSingleSurvival.AllPairPool


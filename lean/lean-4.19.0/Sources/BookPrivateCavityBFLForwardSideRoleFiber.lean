module

public import BookPrivateCavityBFLForwardExceptionalRoleGeometry
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

private theorem roleLiveMem (s : LadderState) (hs : 1≤s.last) {N : ℕ} (a b : Fin N)
    (g : Graph) (f : Fin (s.last+1)→Fin N) :
    f∈ladderLiveRoster s hs N a b g ↔
      Function.Injective f ∧ f ⟨0,by omega⟩=a ∧ f ⟨1,by omega⟩=b ∧
      ∀ e∈s.edges,canonicalEdge (bflVertex s f e.1) (bflVertex s f e.2)∈g := by
  classical
  simp only [ladderLiveRoster,liveRootedExtensions,bflEmbeddingRoster,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨hi,h0,h1⟩,hG⟩
    exact ⟨hi,h0,h1,fun e he => hG _ (Finset.mem_image_of_mem _ he)⟩
  · rintro ⟨hi,h0,h1,hG⟩
    refine ⟨⟨hi,h0,h1⟩,?_⟩
    intro d hd
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
    exact hG e he

def sideRoleRestrict {N : ℕ} (s t : LadderState) (σ : ℕ→ℕ)
    (hσ : ∀ i≤s.last,σ i≤t.last) (f : Fin (t.last+1)→Fin N) : Fin (s.last+1)→Fin N :=
  fun i => f ⟨σ i, Nat.lt_succ_iff.mpr (hσ i (Nat.lt_succ_iff.mp i.isLt))⟩

theorem sideRole_vertex_restrict {N : ℕ} (s t : LadderState) (σ : ℕ→ℕ)
    (hσ : ∀ i≤s.last,σ i≤t.last) (f : Fin (t.last+1)→Fin N) (i : ℕ) (hi : i≤s.last) :
    bflVertex s (sideRoleRestrict s t σ hσ f) i=bflVertex t f (σ i) := by
  unfold bflVertex
  rw [dite_eq_left (by omega : i<s.last+1),dite_eq_left (Nat.lt_succ_iff.mpr (hσ i hi))]
  rfl

/-- The proxy lives on exactly the root-root tests, and any live target
projects to a live proxy. The target labels may be moved, not just
truncated to a prefix. -/
theorem roleRestrict_mem {N : ℕ} (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (σ : ℕ→ℕ) (hσ : ∀ i≤s.last,σ i≤t.last)
    (hIn : Set.InjOn σ ↑(Finset.range (s.last+1))) (h0 : σ 0=0) (h1 : σ 1=1)
    (I : Finset ℕ)
    (hEdges : s.edges.image (fun e => (σ e.1,σ e.2)) =
      t.edges.filter (fun e => e.1∈I ∧ e.2∈I))
    (a b : Fin N) (g : Graph) (f : Fin (t.last+1)→Fin N)
    (hf : f∈ladderLiveRoster t ht.1 N a b g) :
    sideRoleRestrict s t σ hσ f∈ladderLiveRoster s hs.1 N a b g := by
  rw [roleLiveMem] at hf ⊢
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hj
    unfold sideRoleRestrict at hj
    exact Fin.ext (hIn (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt)
      (congrArg Fin.val (hf.1 hj)))
  · unfold sideRoleRestrict
    simpa [h0] using hf.2.1
  · unfold sideRoleRestrict
    simpa [h1] using hf.2.2.1
  · intro e he
    have heB := hs.2.1 e he
    rw [sideRole_vertex_restrict s t σ hσ f e.1 (heB.1.le.trans heB.2),
      sideRole_vertex_restrict s t σ hσ f e.2 heB.2]
    have hImg := Finset.mem_image_of_mem (fun e : Edge => (σ e.1,σ e.2)) he
    rw [hEdges] at hImg
    exact hf.2.2.2 _ (Finset.mem_filter.mp hImg).1

set_option maxHeartbeats 1500000 in
/-- For a live proxy, its actual fibre is exactly the full forward
rooted roster with the mapped root labels fixed. In particular, dropping
the root-root edge tests in the forward chart loses no conditions. -/
theorem sideRole_fiber_eq_forward {N : ℕ} (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (σ : ℕ→ℕ) (hσ : ∀ i≤s.last,σ i≤t.last)
    (h0 : σ 0=0) (h1 : σ 1=1)
    (I : Finset ℕ) (hI : (Finset.range (s.last+1)).image σ=I)
    (hEdges : s.edges.image (fun e => (σ e.1,σ e.2)) =
      t.edges.filter (fun e => e.1∈I ∧ e.2∈I))
    (a b : Fin N) (g : Graph) (f : Fin (s.last+1)→Fin N)
    (hf : f∈ladderLiveRoster s hs.1 N a b g)
    (r : ℕ→Fin N) (hr : ∀ i : Fin (s.last+1),r (σ i.val)=f i) :
    (ladderLiveRoster t ht.1 N a b g).filter (fun u => sideRoleRestrict s t σ hσ u=f) =
      fullSideLadderRoster t ht I r g := by
  classical
  have hR0 : r 0=a := by
    have HH := hr ⟨0,by have := hs.1; omega⟩
    rw [h0] at HH
    exact HH.trans ((roleLiveMem s hs.1 a b g f).mp hf).2.1
  have hR1 : r 1=b := by
    have HH := hr ⟨1,by have := hs.1; omega⟩
    rw [h1] at HH
    exact HH.trans ((roleLiveMem s hs.1 a b g f).mp hf).2.2.1
  have hPin (u : Fin (t.last+1)→Fin N) :
      sideRoleRestrict s t σ hσ u=f ↔ ∀ i∈I,bflVertex t u i=(r i).val := by
    constructor
    · intro hu i hi
      rw [←hI] at hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      have hj' := Finset.mem_range.mp hj
      rw [← sideRole_vertex_restrict s t σ hσ u j (by omega), hu]
      unfold bflVertex
      rw [dite_eq_left hj',hr ⟨j,hj'⟩]
    · intro hu
      funext i
      have HH := hu (σ i.val) (hI ▸ Finset.mem_image_of_mem σ (Finset.mem_range.mpr i.isLt))
      have hσi := hσ i.val (Nat.lt_succ_iff.mp i.isLt)
      unfold bflVertex at HH
      rw [dite_eq_left (by omega : σ i.val<t.last+1),hr i] at HH
      exact Fin.ext HH
  ext u
  unfold fullSideLadderRoster
  rw [hR0,hR1]
  let A := ladderLiveRoster (rootFilteredLadder I t) ht.1 N a b g
  let p (z : Fin (t.last+1) → Fin N) := ∀ i∈I,bflVertex t z i=(r i).val
  have hM : u ∈ restrictedRoster (rootFilteredLadder I t) ht.1 N a b g p ↔ u ∈ A ∧ p u := by
    unfold restrictedRoster
    exact @Finset.mem_filter (Fin (t.last+1) → Fin N) p (fun z => Classical.propDecidable (p z)) A u
  refine Iff.trans ?_ hM.symm
  simp only [Finset.mem_filter,A,p]
  rw [hPin]
  constructor <;> rintro ⟨hL,hP⟩ <;> refine ⟨?_,hP⟩
  · have hL := (roleLiveMem t ht.1 a b g u).mp hL
    apply (roleLiveMem (rootFilteredLadder I t) ht.1 a b g u).mpr
    refine ⟨hL.1,hL.2.1,hL.2.2.1,?_⟩
    intro e he
    exact hL.2.2.2 e (Finset.mem_filter.mp he).1
  · have hL := (roleLiveMem (rootFilteredLadder I t) ht.1 a b g u).mp hL
    have hf := (roleLiveMem s hs.1 a b g f).mp hf
    apply (roleLiveMem t ht.1 a b g u).mpr
    refine ⟨hL.1,hL.2.1,hL.2.2.1,?_⟩
    intro e he
    by_cases hp : e.1∈I ∧ e.2∈I
    · have hImg : e∈s.edges.image (fun e => (σ e.1,σ e.2)) :=
        hEdges ▸ Finset.mem_filter.mpr ⟨he,hp⟩
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hImg
      have hBd := hs.2.1 d hd
      have hR := (hPin u).mpr hP
      rw [← sideRole_vertex_restrict s t σ hσ u d.1 (hBd.1.le.trans hBd.2),
        ← sideRole_vertex_restrict s t σ hσ u d.2 hBd.2,hR]
      exact hf.2.2.2 d hd
    · exact hL.2.2.2 e (Finset.mem_filter.mpr ⟨he,hp⟩)

set_option maxHeartbeats 1500000 in
/-- Exact side-role numerator, evaluated on the same live finite rosters
as the accepted-chain drift. The hazard is attached to the correctly
renamed proxy edge; the second factor is the actual forward roster. -/
theorem side_role_weighted_fiber_exact {N : ℕ} (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (σ : ℕ→ℕ) (hσ : ∀ i≤s.last,σ i≤t.last)
    (hIn : Set.InjOn σ ↑(Finset.range (s.last+1))) (h0 : σ 0=0) (h1 : σ 1=1)
    (I : Finset ℕ) (hI : (Finset.range (s.last+1)).image σ=I)
    (hEdges : s.edges.image (fun e => (σ e.1,σ e.2)) =
      t.edges.filter (fun e => e.1∈I ∧ e.2∈I))
    (a b : Fin N) (T : Finset Offer) (g : Graph)
    (r : (Fin (s.last+1)→Fin N)→ℕ→Fin N) (hr : ∀ f i,r f (σ i.val)=f i)
    (ed : Edge) (he : ed∈s.edges) :
    bflRoleNumerator t ht.1 N a b T g (σ ed.1,σ ed.2) =
      ∑ f∈ladderLiveRoster s hs.1 N a b g,
        ((trackingWedges T g (canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2))).card:ℝ) *
          ((fullSideLadderRoster t ht I (r f) g).card:ℝ) := by
  classical
  let W := ladderLiveRoster t ht.1 N a b g
  let L := ladderLiveRoster s hs.1 N a b g
  let map := sideRoleRestrict (N:=N) s t σ hσ
  let X (f : Fin (s.last+1)→Fin N) :=
    ((trackingWedges T g (canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2))).card:ℝ)
  have hE := hs.2.1 ed he
  change (∑ u∈W, ((trackingWedges T g (canonicalEdge (bflVertex t u (σ ed.1))
      (bflVertex t u (σ ed.2)))).card:ℝ)) = _
  calc
    _ = ∑ u∈W, X (map u) := by
      apply Finset.sum_congr rfl
      intro u _
      unfold X map
      rw [sideRole_vertex_restrict s t σ hσ u ed.1 (hE.1.le.trans hE.2),
        sideRole_vertex_restrict s t σ hσ u ed.2 hE.2]
    _ = ∑ f∈L, ∑ u∈W.filter (fun u => map u=f), X (map u) := by
      exact (Finset.sum_fiberwise_of_maps_to
        (fun u hu => roleRestrict_mem s t hs ht σ hσ hIn h0 h1 I hEdges a b g u hu)
        (fun u => X (map u))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f hf
      calc
        _ = ∑ _u∈W.filter (fun u => map u=f), X f := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [(Finset.mem_filter.mp hu).2]
        _ = _ := by
          rw [Finset.sum_const,nsmul_eq_mul]
          have H := sideRole_fiber_eq_forward s t hs ht σ hσ h0 h1 I hI hEdges a b g f hf (r f) (hr f)
          change ((W.filter (fun u => map u=f)).card:ℝ)*X f=_
          change (W.filter (fun u => map u=f)) = fullSideLadderRoster t ht I (r f) g at H
          rw [H]
          ring

end JSP960.BookPrivateCavity


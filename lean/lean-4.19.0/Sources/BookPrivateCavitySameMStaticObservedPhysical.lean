module

public import BookPrivateCavitySameMStaticObservedParity
public import BookPrivateCavitySameMStaticObservedEdgeCount
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def decodedRootRows (G : V⊕Bool → V⊕Bool → Bool) : RowState V :=
  (Finset.univ.filter (fun x=>G (Sum.inl x) (Sum.inr true)=true),
    Finset.univ.filter (fun x=>G (Sum.inl x) (Sum.inr false)=true))

noncomputable def decodedExterior (G : V⊕Bool → V⊕Bool → Bool) (hSym : ∀ x y,G x y=G y x) :
    Finset (Sym2 V) :=
  allFullHost (fun x y=>G (Sum.inl x) (Sum.inl y)) (fun _ _=>hSym _ _)

def decodedRootBridge (G : V⊕Bool → V⊕Bool → Bool) : Bool := G (Sum.inr false) (Sum.inr true)

theorem decodedExterior_loopless (G : V⊕Bool → V⊕Bool → Bool) (hSym : ∀ x y,G x y=G y x) :
    ∀ e∈decodedExterior G hSym,¬e.IsDiag := by
  intro e he
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2

theorem pinnedRows_decode_full_graph (G : V⊕Bool → V⊕Bool → Bool) (hSym : ∀ x y,G x y=G y x)
    (hLoop : ∀ x,G x x=false) :
    pinnedTwoRowGraph (decodedExterior G hSym) (decodedRootRows G).1 (decodedRootRows G).2 (decodedRootBridge G)=G := by
  classical
  funext x y
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      change decide (Sym2.mk x y∈decodedExterior G hSym)=G (Sum.inl x) (Sum.inl y)
      by_cases hxy : x=y
      · subst y
        rw [hLoop]
        apply decide_eq_false
        exact fun h=>decodedExterior_loopless G hSym _ h (Sym2.mk_isDiag_iff.mpr rfl)
      · have he : Sym2.mk x y∈decodedExterior G hSym ↔ G (Sum.inl x) (Sum.inl y)=true := by
          unfold decodedExterior allFullHost allOffDiagonal
          constructor
          · intro h
            exact (Finset.mem_filter.mp h).2
          · intro h
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _,fun hd => hxy (Sym2.mk_isDiag_iff.mp hd)⟩,h⟩
        cases h : G (Sum.inl x) (Sum.inl y) <;> simp [he,h]
    | inr b =>
      cases b <;> simp [pinnedTwoRowGraph,decodedRootRows,rowChoice]
  | inr b =>
    cases y with
    | inl y =>
      rw [hSym (Sum.inr b) (Sum.inl y)]
      cases b <;> simp [pinnedTwoRowGraph,decodedRootRows,rowChoice]
    | inr c =>
      cases b <;> cases c <;> simp [pinnedTwoRowGraph,decodedRootBridge,hLoop,hSym]

theorem decoded_pinnedRows_recover (S : Finset (Sym2 V)) (I J : Finset V) (uv : Bool)
    (hS : ∀ e∈S,¬e.IsDiag) :
    decodedRootRows (pinnedTwoRowGraph S I J uv)=(I,J) ∧
    decodedExterior (pinnedTwoRowGraph S I J uv) (pinnedTwoRowGraph_symm S I J uv)=S ∧
    decodedRootBridge (pinnedTwoRowGraph S I J uv)=uv := by
  have hLoop (x : V⊕Bool) : pinnedTwoRowGraph S I J uv x x=false := by
    cases x with
    | inl x =>
      apply decide_eq_false
      exact fun hx=>hS _ hx (Sym2.mk_isDiag_iff.mpr rfl)
    | inr b =>
      simp [pinnedTwoRowGraph]
  have he : decodedRootBridge (pinnedTwoRowGraph S I J uv)=uv := by simp [decodedRootBridge,pinnedTwoRowGraph]
  have h := pinnedRows_decode_full_graph (pinnedTwoRowGraph S I J uv) (pinnedTwoRowGraph_symm S I J uv) hLoop
  rw [he] at h
  have hPair : (decodedRootRows (pinnedTwoRowGraph S I J uv),
    decodedExterior (pinnedTwoRowGraph S I J uv) (pinnedTwoRowGraph_symm S I J uv))=((I,J),S) := by
    apply pinnedTwoRow_code_injective uv
    exact h
  exact ⟨congrArg Prod.fst hPair,congrArg Prod.snd hPair,he⟩

/-- The actual graph observation, before exposing either root row. The interior total
M omits the already observed root bridge. This event specifies no hidden goodness. -/
def physicalCappedObservation (F : Finset (Sym2 V)) (b : Sym2 V→Bool) (p : Finset V)
    (uv : Bool) (M d parity : ℕ) (G : V⊕Bool→V⊕Bool→Bool) : Prop :=
  ∃ hSym : ∀ x y,G x y=G y x,
    (∀ x,G x x=false) ∧ triangleFreeBool G ∧ decodedRootBridge G=uv ∧
    fullExposedEdges (outsideGraphOfSet (decodedExterior G hSym))
      (outsideGraphOfSet_symm (decodedExterior G hSym)) b=F ∧
    (allFullHost G hSym).card=M+(if uv then 1 else 0) ∧
    (∀ x : V,graphVertexDeg G (Sum.inl x)%2=1 ↔ x∈p) ∧
    (∀ c : Bool,graphVertexDeg G (Sum.inr c)≤d+(if uv then 1 else 0) ∧
      graphVertexDeg G (Sum.inr c)%2=(parity+(if uv then 1 else 0))%2)

theorem cappedObservation_from_code (F : Finset (Sym2 V)) (b : Sym2 V→Bool) (p : Finset V)
    (uv : Bool) (M d parity : ℕ) (hFF : ∀ e∈F,b e=false) (hFD : ∀ e∈F,¬e.IsDiag)
    (z : Σ _X : RowState V,Finset (Sym2 V))
    (hz : z∈cappedObservedCodes F (fullMaskedEdges b) p uv M d parity) :
    physicalCappedObservation F b p uv M d parity (pinnedTwoRowGraph z.2 z.1.1 z.1.2 uv) := by
  classical
  obtain ⟨hX,hE⟩ := Finset.mem_sigma.mp hz
  unfold exactObservedExterior at hE
  obtain ⟨hS,hFE,hM,hTri,hP⟩ := Finset.mem_filter.mp hE
  have hSub := Finset.mem_powerset.mp hS
  have hNo (e : Sym2 V) (he : e∈z.2) : ¬e.IsDiag := by
    rcases Finset.mem_union.mp (hSub he) with h|h
    · exact hFD e h
    · exact (Finset.mem_filter.mp h).2.1
  have hLoop (x : V⊕Bool) : pinnedTwoRowGraph z.2 z.1.1 z.1.2 uv x x=false := by
    cases x with
    | inl x =>
      apply decide_eq_false
      exact fun hx=>hNo _ hx (Sym2.mk_isDiag_iff.mpr rfl)
    | inr c => simp [pinnedTwoRowGraph]
  obtain ⟨_,hDecode,hBridge⟩ := decoded_pinnedRows_recover z.2 z.1.1 z.1.2 uv hNo
  let H := pinnedTwoRowGraph_symm z.2 z.1.1 z.1.2 uv
  refine ⟨H,hLoop,hTri,hBridge,?_,?_,(pinnedRows_exterior_parity _ _ _ _ _).mpr hP,?_⟩
  · refine (congrArg (fun E : Finset (Sym2 V) =>
      fullExposedEdges (outsideGraphOfSet E) (outsideGraphOfSet_symm E) b) hDecode).trans ?_
    exact (actual_mask_fibre_exact z.2 F b hNo hFF).mpr ⟨hFE,hSub⟩
  · unfold H
    rw [allFullHost_pinnedTwoRows _ _ _ _ hNo,encodedTwoRootEdges_card,hM]
  · obtain ⟨_,hI,hJ,hIp,hJp⟩ := (Finset.mem_filter.mp hX).2
    intro c
    rw [pinnedRows_degree_root]
    cases c <;> simp only [rowChoice,ite_true,Bool.false_eq_true,ite_false]
    · exact ⟨by omega,by omega⟩
    · exact ⟨by omega,by omega⟩


theorem cappedObservation_code_iff (F : Finset (Sym2 V)) (b : Sym2 V→Bool) (p : Finset V)
    (uv : Bool) (M d parity : ℕ) (hp : parity<2) (hFF : ∀ e∈F,b e=false) (hFD : ∀ e∈F,¬e.IsDiag)
    (G : V⊕Bool→V⊕Bool→Bool) :
    physicalCappedObservation F b p uv M d parity G ↔
    ∃ z ∈ cappedObservedCodes F (fullMaskedEdges b) p uv M d parity,
      pinnedTwoRowGraph z.2 z.1.1 z.1.2 uv=G := by
  classical
  constructor
  · rintro ⟨hSym,hLoop,hTri,hBridge,hF,hCount,hP,hRows⟩
    let X := decodedRootRows G
    let E := decodedExterior G hSym
    have hNo := decodedExterior_loopless G hSym
    have hG : pinnedTwoRowGraph E X.1 X.2 uv=G := by
      have h := pinnedRows_decode_full_graph G hSym hLoop
      rw [hBridge] at h
      exact h
    have hT : triangleFreeBool (pinnedTwoRowGraph E X.1 X.2 uv) := hG.symm ▸ hTri
    have hPc : symmDiff (incidenceBoundary outsideEndpoints E) (symmDiff X.1 X.2)=p :=
      (pinnedRows_exterior_parity _ _ _ _ _).mp (hG.symm ▸ hP)
    obtain ⟨hFE,hSub⟩ := (actual_mask_fibre_exact E F b hNo hFF).mp hF
    obtain ⟨_,hDis,hCross⟩ := (pinned_two_row_triangle_free_iff E X.1 X.2 uv hNo).mp hT
    have hM : E.card + X.1.card + X.2.card=M := by
      have hh : (allFullHost (pinnedTwoRowGraph E X.1 X.2 uv)
          (pinnedTwoRowGraph_symm E X.1 X.2 uv)).card=M+(if uv then 1 else 0) := by
        exact (show ∀ (H : V⊕Bool→V⊕Bool→Bool) (hs : ∀ x y,H x y=H y x), H=G →
          (allFullHost H hs).card=M+(if uv then 1 else 0) from by
            intro H hs hh
            cases hh
            exact hCount) _ _ hG
      rw [allFullHost_pinnedTwoRows _ _ _ _ hNo,encodedTwoRootEdges_card] at hh
      change E.card + X.1.card + X.2.card + (if uv then 1 else 0)=M+(if uv then 1 else 0) at hh
      omega
    have hD (c : Bool) : (rowChoice X.1 X.2 c).card≤d ∧ (rowChoice X.1 X.2 c).card%2=parity := by
      have h := hRows c
      rw [← hG,pinnedRows_degree_root] at h
      exact ⟨by omega,by omega⟩
    have hi := hD true
    have hj := hD false
    simp [rowChoice] at hi hj
    refine ⟨⟨X,E⟩,Finset.mem_sigma.mpr ⟨?_,?_⟩,hG⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨Finset.disjoint_left.mpr
        (fun e hf hb=>(Finset.disjoint_left.mp hDis) (hFE hf) hb),hCross⟩,
        hi.1,hj.1,hi.2,hj.2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSub,hFE,hM,hT,hPc⟩
  · rintro ⟨z,hz,rfl⟩
    exact cappedObservation_from_code F b p uv M d parity hFF hFD z hz

end JSP960.BookPrivateCavity.SameM

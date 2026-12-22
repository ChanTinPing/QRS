module

public import BookPrivateCavitySameMStaticObservedMixture
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Actual static sample space before fixing the total edge count. The parity
constraint is on all vertices in the full graph, not only the observed roots. -/
def StaticParityGraph (k : ℕ) (G : V⊕Bool→V⊕Bool→Bool) : Prop :=
  (∀ x y,G x y=G y x) ∧ (∀ x,G x x=false) ∧ triangleFreeBool G ∧
    ∀ x,graphVertexDeg G x%2=k

abbrev StaticParityGraphType (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :=
  {G : V⊕Bool→V⊕Bool→Bool // StaticParityGraph k G}

noncomputable instance (k : ℕ) : Fintype (StaticParityGraphType V k) :=
  @Subtype.fintype _ _ (fun _=>Classical.propDecidable _) _

def actualGraphOutsideParity (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) : Finset V :=
  Finset.univ.filter (fun _=>k=1)

def actualGraphRowParity (k : ℕ) (uv : Bool) : ℕ :=
  (k+2-(if uv then 1 else 0))%2

theorem actualGraphRowParity_add_bridge (k : ℕ) (hp : k<2) (uv : Bool) :
    (actualGraphRowParity k uv+(if uv then 1 else 0))%2=k := by
  cases uv <;> simp only [actualGraphRowParity,ite_false,ite_true,Bool.false_eq_true] <;> omega

noncomputable def parityGraphObsExterior {k : ℕ} (G : StaticParityGraphType V k)
    (b : Sym2 V→Bool) : Finset (Sym2 V) :=
  fullExposedEdges (outsideGraphOfSet (decodedExterior G.1 G.2.1))
    (outsideGraphOfSet_symm (decodedExterior G.1 G.2.1)) b

noncomputable def parityGraphObsInteriorCount {k : ℕ} (G : StaticParityGraphType V k) : ℕ :=
  (decodedExterior G.1 G.2.1).card + (decodedRootRows G.1).1.card + (decodedRootRows G.1).2.card

theorem parityGraphObsTotal {k : ℕ} (G : StaticParityGraphType V k) :
    (allFullHost G.1 G.2.1).card =
    parityGraphObsInteriorCount G + (if decodedRootBridge G.1 then 1 else 0) := by
  have h := pinnedRows_decode_full_graph G.1 G.2.1 G.2.2.1
  have hh : ∀ (A : V⊕Bool→V⊕Bool→Bool) (S : ∀ x y,A x y=A y x), A=G.1 →
      (allFullHost A S).card=(allFullHost G.1 G.2.1).card := by
    intro H S he
    cases he
    rfl
  rw [←hh _ (pinnedTwoRowGraph_symm _ _ _ _) h,allFullHost_pinnedTwoRows _ _ _ _ (decodedExterior_loopless G.1 G.2.1),
    encodedTwoRootEdges_card]
  rfl

theorem physicalCappedObservation_on_parity_graph {k : ℕ} (G : StaticParityGraphType V k)
    (hk : k<2) (b : Sym2 V→Bool) (F : Finset (Sym2 V)) (M d : ℕ) (uv : Bool) :
    physicalCappedObservation F b (actualGraphOutsideParity V k) uv M d (actualGraphRowParity k uv) G.1 ↔
    decodedRootBridge G.1=uv ∧ parityGraphObsExterior G b=F ∧ parityGraphObsInteriorCount G=M ∧
      (∀ c : Bool,graphVertexDeg G.1 (Sum.inr c)≤d+(if uv then 1 else 0)) := by
  constructor
  · rintro ⟨hS,_,_,hUv,hF,hM,_,hDeg⟩
    refine ⟨hUv,hF,?_,fun c=>(hDeg c).1⟩
    have hh := parityGraphObsTotal G
    rw [hUv] at hh
    have h' : (allFullHost G.1 G.2.1).card=M+(if uv then 1 else 0) := hM
    omega
  · rintro ⟨he,hF,hM,hDeg⟩
    refine ⟨G.2.1,G.2.2.1,G.2.2.2.1,he,hF,?_,?_,?_⟩
    · rw [parityGraphObsTotal G,hM,he]
    · intro x
      rw [G.2.2.2.2]
      by_cases h : k=1 <;> simp [actualGraphOutsideParity,h]
    · intro c
      exact ⟨hDeg c,(G.2.2.2.2 _).trans (actualGraphRowParity_add_bridge k hk uv).symm⟩


theorem physicalCappedObservation_staticParity {k : ℕ} (hk : k<2)
    (b : Sym2 V→Bool) (F : Finset (Sym2 V)) (M d : ℕ) (uv : Bool)
    (G : V⊕Bool→V⊕Bool→Bool)
    (h : physicalCappedObservation F b (actualGraphOutsideParity V k) uv M d (actualGraphRowParity k uv) G) :
    StaticParityGraph k G := by
  rcases h with ⟨sym,hl,ht,_,_,_,hP,hD⟩
  refine ⟨sym,hl,ht,?_⟩
  intro x
  cases x with
  | inl x =>
    have hp := hP x
    have h' : x∈actualGraphOutsideParity V k ↔ k=1 := by
      by_cases h : k=1 <;> simp [actualGraphOutsideParity,h]
    rw [h'] at hp
    omega
  | inr c =>
    rw [(hD c).2,actualGraphRowParity_add_bridge k hk uv]


noncomputable def staticGraphEdgeCount {k : ℕ} (G : StaticParityGraphType V k) :
    Fin (Fintype.card (Sym2 (V⊕Bool))+1) :=
  ⟨(allFullHost G.1 G.2.1).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩

abbrev StaticCappedKey (V : Type*) [Fintype V] [DecidableEq V] :=
  (Sym2 V→Bool) × (Fin (Fintype.card (Sym2 (V⊕Bool))+1) ×
    (Bool × (Finset (Sym2 V) × Bool)))

def staticDegreeCap {k : ℕ} (d : ℕ) (G : StaticParityGraphType V k) : Prop :=
  ∀ c : Bool,graphVertexDeg G.1 (Sum.inr c)≤d+(if decodedRootBridge G.1 then 1 else 0)

noncomputable def staticCappedKey {k : ℕ} (d : ℕ)
    (x : StaticParityGraphType V k × (Sym2 V→Bool)) : StaticCappedKey V := by
  classical
  exact (x.2,(staticGraphEdgeCount x.1,(decodedRootBridge x.1.1,
    (parityGraphObsExterior x.1 x.2,decide (staticDegreeCap d x.1)))))

theorem staticCappedKey_eq_good_fibre {k : ℕ} (hk : k<2) (d : ℕ)
    (x : StaticParityGraphType V k × (Sym2 V→Bool)) (b : Sym2 V→Bool)
    (m : Fin (Fintype.card (Sym2 (V⊕Bool))+1)) (uv : Bool) (F : Finset (Sym2 V))
    (hm : (if uv then 1 else 0)≤m.val) :
    staticCappedKey d x=(b,(m,(uv,(F,true)))) ↔
    x.2=b ∧ physicalCappedObservation F b (actualGraphOutsideParity V k)
      uv (m.val-(if uv then 1 else 0)) d (actualGraphRowParity k uv) x.1.1 := by
  classical
  rw [physicalCappedObservation_on_parity_graph x.1 hk]
  unfold staticCappedKey
  simp only [Prod.mk.injEq,decide_eq_true_eq]
  unfold staticDegreeCap
  constructor
  · rintro ⟨hb,hc,hu,he,hD⟩
    have h := parityGraphObsTotal x.1
    rw [hu] at h hD
    have hc' := congrArg Fin.val hc
    change (allFullHost x.1.1 x.1.2.1).card=m.val at hc'
    exact ⟨hb,hu,hb ▸ he,by omega,hD⟩
  · rintro ⟨hb,hu,he,hM,hD⟩
    refine ⟨hb,?_,hu,hb.symm ▸ he,?_⟩
    · apply Fin.ext
      change (allFullHost x.1.1 x.1.2.1).card=m.val
      have h := parityGraphObsTotal x.1
      rw [hu,hM] at h
      omega
    · simpa only [hu] using! hD

end JSP960.BookPrivateCavity.SameM

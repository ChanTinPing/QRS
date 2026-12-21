module

public import BookPrivateCavitySameMStaticObservedLiteralCross
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
open Reservoir
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

noncomputable local instance (w : (I×Bool)↪(V⊕Bool)) : Fintype (rootOutside w) :=
  @Subtype.fintype _ _ (fun _=>Classical.propDecidable _) _

local instance (w : (I×Bool)↪(V⊕Bool)) : DecidableEq (rootOutside w) := by
  unfold rootOutside; infer_instance

noncomputable def literalEmptyBlockRoster {k : ℕ} (w : (I×Bool)↪(V⊕Bool))
    (G : StaticParityGraphType V k) : Finset (StaticParityGraphType V k) := by
  classical
  exact Finset.univ.filter (fun H=>literalEmptyBlockKey w H=literalEmptyBlockKey w G)

set_option maxHeartbeats 400000 in
theorem literalEmptyBlock_fibre_exact {k : ℕ} (w : (I×Bool)↪(V⊕Bool)) (G : StaticParityGraphType V k)
    (hEmpty : ∀ a b,G.1 (w a) (w b)=false)
    (f : (I → Bool → rootOutside w → Bool) → ℝ) :
    (∑ H∈literalEmptyBlockRoster w G, f (blockRow H.1 w)) =
      jointColourE (blockExterior G.1 w) (blockRow G.1 w) k f *
        ((literalEmptyBlockRoster w G).card:ℝ) := by
  classical
  let A := blockExterior G.1 w
  let r₀ := blockRow G.1 w
  let good (r : I → Bool → rootOutside w → Bool) := ∀ i,colourPairAllowed A (r₀ i) (r i) k
  let F := literalEmptyBlockRoster w G
  let e := literalEmptyBlockFibreEquiv w G hEmpty
  have hA : triangleFreeBool A := fun x y z=>G.2.2.2.1 x.1 y.1 z.1
  have hi (g : (I → Bool → rootOutside w → Bool) → ℝ) :
      (∑ r,jointColourIndicator A r₀ r k*g r) = ∑ r : {r // good r},g r.1 := by
    unfold jointColourIndicator
    simp only [multiRoot_colour_fibre_factor A r₀ _ k hA]
    rw [←sum_real_indicator_as_subtype good]
    apply Finset.sum_congr rfl
    intro r _
    change (if good r then 1 else 0)*g r=(if good r then g r else 0)
    split <;> simp
  have hEq (g : (I → Bool → rootOutside w → Bool) → ℝ) :
      (∑ H∈F,g (blockRow H.1 w))=∑ r : {r // good r},g r.1 := by
    calc
      _ = ∑ H : {H : StaticParityGraphType V k // literalEmptyBlockKey w H=literalEmptyBlockKey w G},
          g (blockRow H.1.1 w) :=
        Finset.sum_subtype (p:=fun H=>literalEmptyBlockKey (k:=k) w H=literalEmptyBlockKey w G) _
          (fun H=>by simp [F,literalEmptyBlockRoster]) (fun H=>g (blockRow H.1 w))
      _ = ∑ r : {r // good r},g (blockRow (e r).1.1 w) :=
        (e.sum_comp (fun H=>g (blockRow H.1.1 w))).symm
      _ = _ := Finset.sum_congr rfl (fun r _=>congrArg g (emptyBlockRecolour_decode w A r.1).2.1)
  have hCard : (F.card:ℝ)=∑ r,jointColourIndicator A r₀ r k := by
    rw [←show (∑ _H∈F,(1:ℝ))=F.card by simp,←show
      (∑ r,jointColourIndicator A r₀ r k*(1:ℝ))=∑ r,jointColourIndicator A r₀ r k by simp,hEq (fun _=>1),hi]
  have hPosNat : 0<F.card := Finset.card_pos.mpr ⟨G,by simp [F,literalEmptyBlockRoster]⟩
  have hN : (F.card:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hPosNat)
  change (∑ H∈F,f (blockRow H.1 w))=jointColourE A r₀ k f*(F.card:ℝ)
  unfold jointColourE
  rw [hEq,hi,←hCard,div_mul_cancel₀ _ hN]

theorem literalEmptyBlock_fibre_score_bound {k : ℕ} (w : (I×Bool)↪(V⊕Bool)) (G : StaticParityGraphType V k)
    (hEmpty : ∀ a b,G.1 (w a) (w b)=false) (W : I → rootOutside w×rootOutside w → ℝ)
    (B M χ : ℝ) (hB : 0≤B) (hM : 0≤M)
    (hs : ∀ x y,blockExterior G.1 w x y=blockExterior G.1 w y x)
    (hl : ∀ x,blockExterior G.1 w x x=false)
    (hW : ∀ i xy,xy.1∈xorRowsSupport (blockRow G.1 w i) → xy.2∈xorRowsSupport (blockRow G.1 w i) → |W i xy|≤B)
    (hSize : ∀ i j,restrictedComponentSize (xorRowsSupport (blockRow G.1 w i))
      (literalRowComponent (blockExterior G.1 w) (blockRow G.1 w i) hs hl) j≤M)
    (hC : ∀ i,restrictedComponentSquareMass (xorRowsSupport (blockRow G.1 w i))
      (literalRowComponent (blockExterior G.1 w) (blockRow G.1 w i) hs hl)≤χ)
    (hN : 0<(Fintype.card I:ℝ)) :
    let f (r : I → Bool → rootOutside w → Bool) :=
      ((∑ i,rowCrossPayoff (literalRowComponent (blockExterior G.1 w) (blockRow G.1 w i) hs hl)
        (W i) (r i))/(Fintype.card I:ℝ))^2
    let F := literalEmptyBlockRoster w G
    (∑ H∈F,f (blockRow H.1 w)) ≤
      ((8*B^2*χ^2)/(Fintype.card I:ℝ)+(2*B*M^2)^2)*(F.card:ℝ) := by
  dsimp only
  rw [literalEmptyBlock_fibre_exact w G hEmpty
    (fun r=>((∑ i,rowCrossPayoff (literalRowComponent (blockExterior G.1 w) (blockRow G.1 w i) hs hl)
      (W i) (r i))/(Fintype.card I:ℝ))^2)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact literal_jointColour_cross_any_parity _ _ k (fun x y z=>G.2.2.2.1 x.1 y.1 z.1)
    (emptyBlock_true_rows_admissible w G hEmpty) hs hl W B M χ hB hM hW hSize hC hN

theorem static_observedDensity_from_edge_count {k : ℕ} (G : StaticParityGraphType V k) :
    observedDensity G.1 =
      (2*(staticGraphEdgeCount G).val:ℝ)/((Fintype.card (V⊕Bool):ℝ)*((Fintype.card (V⊕Bool):ℝ)-1)) := by
  classical
  have h := bool_degree_sum_edges G.1 G.2.1 G.2.2.1
  unfold observedDensity
  congr 1
  have he (x : V⊕Bool) : observedDegree G.1 x=(graphVertexDeg G.1 x:ℝ) := by
    unfold observedDegree graphVertexDeg
    push_cast
    apply Finset.sum_congr rfl
    intro y _
    cases G.1 x y <;> simp
  simp_rw [he,←Nat.cast_sum,h,Nat.cast_mul,Nat.cast_ofNat]
  rfl

theorem staticColorCenter_same_M {k : ℕ} (G H : StaticParityGraphType V k)
    (h : staticGraphEdgeCount G=staticGraphEdgeCount H) : physicalColorCenter G.1=physicalColorCenter H.1 := by
  unfold physicalColorCenter
  rw [static_observedDensity_from_edge_count,static_observedDensity_from_edge_count,h]

noncomputable def literalBlockCrossSquare {k : ℕ} (w : (I×Bool)↪(V⊕Bool)) (G : StaticParityGraphType V k) : ℝ :=
  let A := blockExterior G.1 w
  let r := blockRow G.1 w
  let C i := literalRowComponent A (r i) (fun x y=>G.2.1 x.1 y.1) (fun x=>G.2.2.1 x.1)
  ((∑ i,rowCrossPayoff (C i) (reducedSamplePairWeight A (physicalColorCenter G.1)) (r i))/(Fintype.card I:ℝ))^2

omit [DecidableEq V] in
theorem literalRowComponent_eq_of_support (A : V → V → Bool) (r₀ r : Bool → V → Bool)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) (hR : xorRowsSupport r=xorRowsSupport r₀) :
    literalRowComponent A r hs hl=literalRowComponent A r₀ hs hl := by
  unfold literalRowComponent rowXorComp neighborComponent
  have he : rowXorNeighbors A (rowBoolState r)=rowXorNeighbors A (rowBoolState r₀) := by
    funext x
    ext y
    have h (z : V) : r false z≠r true z ↔ r₀ false z≠r₀ true z := by
      have h := congrArg (fun R : Finset V=>z∈R) hR
      exact Iff.of_eq (by simpa [xorRowsSupport] using h)
    rw [mem_rowXorNeighbors,mem_rowXorNeighbors,rowBoolState_exclusive,rowBoolState_exclusive,
      rowBoolState_exclusive,rowBoolState_exclusive,h x,h y]
  have hG : neighborSimpleGraph (rowXorNeighbors A (rowBoolState r))
      (rowXorNeighbors_symm A (rowBoolState r) hs) (rowXorNeighbors_loopless A (rowBoolState r) hl)=
      neighborSimpleGraph (rowXorNeighbors A (rowBoolState r₀))
      (rowXorNeighbors_symm A (rowBoolState r₀) hs) (rowXorNeighbors_loopless A (rowBoolState r₀) hl) := by
    ext x y
    change y∈rowXorNeighbors A (rowBoolState r) x ↔ y∈rowXorNeighbors A (rowBoolState r₀) x
    rw [he]
  exact congrArg (fun H : SimpleGraph V=>fun x=> (H.connectedComponentMk x).out) hG

omit [DecidableEq I] in
theorem literalBlockCrossSquare_freeze {k : ℕ} (w : (I×Bool)↪(V⊕Bool))
    (G H : StaticParityGraphType V k) (hEmpty : ∀ a b,G.1 (w a) (w b)=false)
    (hKey : literalEmptyBlockKey w H=literalEmptyBlockKey w G) :
    literalBlockCrossSquare w H =
      ((∑ i,rowCrossPayoff (literalRowComponent (blockExterior G.1 w) (blockRow G.1 w i)
        (fun x y=>G.2.1 x.1 y.1) (fun x=>G.2.2.1 x.1))
        (reducedSamplePairWeight (blockExterior G.1 w) (physicalColorCenter G.1)) (blockRow H.1 w i)) /
          (Fintype.card I:ℝ))^2 := by
  let A := blockExterior G.1 w
  let r₀ := blockRow G.1 w
  let r := blockRow H.1 w
  have hGeo : blockExterior H.1 w=A := congrArg Prod.fst hKey
  have hM : staticGraphEdgeCount H=staticGraphEdgeCount G := congrArg (fun key=>key.2.2.2) hKey
  have hAllowed (i : I) : colourPairAllowed A (r₀ i) (r i) k :=
    ((literalEmptyBlockFibreEquiv w G hEmpty).symm ⟨H,hKey⟩).2 i
  have hColor := staticColorCenter_same_M H G hM
  unfold literalBlockCrossSquare
  dsimp only
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [hColor]
  have hComp : literalRowComponent (blockExterior H.1 w) (r i) (fun x y=>H.2.1 x.1 y.1) (fun x=>H.2.2.1 x.1)=
      literalRowComponent A (r₀ i) (fun x y=>G.2.1 x.1 y.1) (fun x=>G.2.2.1 x.1) := by
    have hlit (B : rootOutside w → rootOutside w → Bool) (hs : ∀ x y,B x y=B y x) (hl : ∀ x,B x x=false)
        (he : B=A) :
        literalRowComponent B (r i) hs hl =
          literalRowComponent A (r i) (fun x y=>G.2.1 x.1 y.1) (fun x=>G.2.2.1 x.1) := by
      subst B
      rfl
    exact (hlit _ _ _ hGeo).trans (literalRowComponent_eq_of_support A (r₀ i) (r i) _ _
      (allowedRows_same_xor_support A (r₀ i) (r i) k (hAllowed i)))
  rw [hComp,hGeo]


def zeroDiagonalWeight {X : Type*} [DecidableEq X] (W : X×X → ℝ) (xy : X×X) : ℝ :=
  if xy.1=xy.2 then 0 else W xy

theorem rowCrossPayoff_zeroDiagonal {J X : Type*} [Fintype X] [DecidableEq X] [DecidableEq J]
    (C : X → J) (W : X×X → ℝ) (r : Bool → X → Bool) :
    rowCrossPayoff C (zeroDiagonalWeight W) r=rowCrossPayoff C W r := by
  unfold rowCrossPayoff
  apply Finset.sum_congr rfl
  intro xy hxy
  have hne : xy.1≠xy.2 := fun h=>(Finset.mem_filter.mp hxy).2 (congrArg C h)
  simp [zeroDiagonalWeight,hne]
    
theorem zeroDiagonalWeight_bound {X : Type*} [DecidableEq X] (W : X×X → ℝ) (xy : X×X)
    (B : ℝ) (hB : 0≤B) (hW : xy.1≠xy.2 → |W xy|≤B) :
    |zeroDiagonalWeight W xy|≤B := by
  unfold zeroDiagonalWeight
  split
  · simpa using hB
  · exact hW ‹_›

structure LiteralBlockVarianceGate {k : ℕ} (w : (I×Bool)↪(V⊕Bool))
    (B M χ : ℝ) (G : StaticParityGraphType V k) : Prop where
  empty : ∀ a b,G.1 (w a) (w b)=false
  weight : ∀ i xy,xy.1∈xorRowsSupport (blockRow G.1 w i) → xy.2∈xorRowsSupport (blockRow G.1 w i) → xy.1≠xy.2 →
    |reducedSamplePairWeight (blockExterior G.1 w) (physicalColorCenter G.1) xy|≤B
  size : ∀ i j,restrictedComponentSize (xorRowsSupport (blockRow G.1 w i))
    (literalRowComponent (blockExterior G.1 w) (blockRow G.1 w i)
      (fun x y=>G.2.1 x.1 y.1) (fun x=>G.2.2.1 x.1)) j≤M
  sus : ∀ i,restrictedComponentSquareMass (xorRowsSupport (blockRow G.1 w i))
    (literalRowComponent (blockExterior G.1 w) (blockRow G.1 w i)
      (fun x y=>G.2.1 x.1 y.1) (fun x=>G.2.2.1 x.1))≤χ

theorem staticCommon_literal_block_second {k : ℕ} (w : (I×Bool)↪(V⊕Bool))
    (B M χ : ℝ) (hB : 0≤B) (hM : 0≤M) (hI : 0<(Fintype.card I:ℝ))
    (P : StaticParityGraphType V k → ℝ) (hP : ∀ G,0≤P G) (hTot : ∑ G,P G≤1)
    (kept : StaticParityGraphType V k → Bool)
    (hKeep : ∀ G,kept G=true→LiteralBlockVarianceGate w B M χ G) :
    staticCommonGatedMoment P kept (literalBlockCrossSquare w)≤
      (8*B^2*χ^2)/(Fintype.card I:ℝ)+(2*B*M^2)^2 := by
  classical
  let O := literalEmptyBlockKey (k:=k) w
  let Key := Set.range O
  letI : Fintype Key := Fintype.ofFinite _
  let observe (G : StaticParityGraphType V k) : Key := ⟨O G,G,rfl⟩
  let Q := fun key : Key=>uniformMatchingSection staticGraphEdgeCount P key.1.2.2.2
  let visible := fun key=>decide (∃ G : StaticParityGraphType V k, observe G=key ∧ LiteralBlockVarianceGate w B M χ G)
  let C := (8*B^2*χ^2)/(Fintype.card I:ℝ)+(2*B*M^2)^2
  have hTotal : (∑ G,Q (observe G))≤1 := by
    change (∑ G,uniformMatchingSection staticGraphEdgeCount P (staticGraphEdgeCount G))≤1
    exact (uniformMatchingSection_total staticGraphEdgeCount P).trans_le hTot
  have hb := common_observation_weighted_moment observe P Q kept visible (literalBlockCrossSquare w) C
    (fun _=>uniformMatchingSection_nonneg staticGraphEdgeCount P hP _) (fun _=>sq_nonneg _)
    (by unfold C; positivity) hTotal ?_ ?_
  · unfold staticCommonGatedMoment
    refine le_trans (le_of_eq ?_) hb
    apply Finset.sum_congr rfl
    intro G _
    cases hG : kept G <;> simp [hG,Q,observe,O,literalEmptyBlockKey,staticCommonMass]
  · intro key hk
    obtain ⟨G,hKey,hG⟩ := of_decide_eq_true hk
    subst key
    have hf := literalEmptyBlock_fibre_score_bound w G hG.empty
      (fun _=>zeroDiagonalWeight (reducedSamplePairWeight (blockExterior G.1 w) (physicalColorCenter G.1)))
      B M χ hB hM (fun x y=>G.2.1 x.1 y.1) (fun x=>G.2.2.1 x.1)
      (fun i xy h1 h2=>zeroDiagonalWeight_bound _ xy B hB (hG.weight i xy h1 h2)) hG.size hG.sus hI
    simp only [rowCrossPayoff_zeroDiagonal] at hf
    have hF : (Finset.univ.filter (fun H=>observe H=observe G))=literalEmptyBlockRoster w G := by
      ext H
      simp [observe,O,Subtype.ext_iff,literalEmptyBlockRoster]
    rw [hF]
    refine (le_of_eq ?_).trans hf
    apply Finset.sum_congr rfl
    intro H hH
    exact literalBlockCrossSquare_freeze w G H hG.empty (Finset.mem_filter.mp hH).2
  · intro G hG
    exact decide_eq_true ⟨G,rfl,hKeep G hG⟩

end JSP960.BookPrivateCavity.SameM

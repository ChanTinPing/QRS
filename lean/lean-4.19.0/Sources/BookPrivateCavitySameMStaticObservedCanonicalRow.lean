module

public import BookPrivateCavitySameMStaticObservedBlockMoment
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
open Reservoir
variable {V : Type*} [Fintype V] [DecidableEq V]

def canonicalColourRows (A : V⊕Bool → V⊕Bool → Bool) (b : Bool) (x : V) :=
  A (Sum.inr b) (Sum.inl x)

def canonicalSpokeMass (r : Bool → V → Bool) (x : V) : ℕ :=
  (if r false x then 1 else 0)+(if r true x then 1 else 0)

noncomputable def canonicalRecolour {k : ℕ} (G : StaticParityGraphType V k) (r : Bool → V → Bool) :
    V⊕Bool → V⊕Bool → Bool :=
  pinnedTwoRowGraph (decodedExterior G.1 G.2.1) (rowBoolState r).2 (rowBoolState r).1 (decodedRootBridge G.1)

theorem canonicalRecolour_roundtrip {k : ℕ} (G : StaticParityGraphType V k) :
    canonicalRecolour G (canonicalColourRows G.1)=G.1 := by
  unfold canonicalRecolour
  have h : ((rowBoolState (canonicalColourRows G.1)).2,(rowBoolState (canonicalColourRows G.1)).1)=
      decodedRootRows G.1 := by
    unfold decodedRootRows rowBoolState canonicalColourRows
    simp only [G.2.1 (Sum.inr _) (Sum.inl _)]
  have h1 : (rowBoolState (canonicalColourRows G.1)).2=(decodedRootRows G.1).1 := congrArg Prod.fst h
  have h2 : (rowBoolState (canonicalColourRows G.1)).1=(decodedRootRows G.1).2 := congrArg Prod.snd h
  rw [h1,h2]
  exact pinnedRows_decode_full_graph G.1 G.2.1 G.2.2.1

theorem canonicalRecolour_adjacency {k : ℕ} (G : StaticParityGraphType V k) (r : Bool → V → Bool) :
    (∀ x y,canonicalRecolour G r (Sum.inl x) (Sum.inl y)=parityGraphOutside G x y) ∧
    canonicalColourRows (canonicalRecolour G r)=r ∧
    decodedRootBridge (canonicalRecolour G r)=decodedRootBridge G.1 := by
  refine ⟨fun x y=>rfl,?_,?_⟩
  · funext b x
    cases b <;> simp [canonicalColourRows,canonicalRecolour,pinnedTwoRowGraph,rowBoolState,rowChoice]
  · rfl

theorem canonicalRecolour_ext_degree {k : ℕ} (G : StaticParityGraphType V k) (r : Bool → V → Bool) (x : V) :
    graphVertexDeg (canonicalRecolour G r) (Sum.inl x)=
      graphVertexDeg (parityGraphOutside G) x+canonicalSpokeMass r x := by
  unfold graphVertexDeg canonicalSpokeMass
  rw [Fintype.sum_sum_type]
  congr 1
  have hs := pinnedTwoRowGraph_symm (decodedExterior G.1 G.2.1) (rowBoolState r).2 (rowBoolState r).1 (decodedRootBridge G.1)
  simp_rw [show ∀ b,canonicalRecolour G r (Sum.inl x) (Sum.inr b)=r b x by
      intro b
      rw [show canonicalRecolour G r (Sum.inl x) (Sum.inr b)=canonicalRecolour G r (Sum.inr b) (Sum.inl x) from hs _ _]
      exact congrFun (congrFun (canonicalRecolour_adjacency G r).2.1 b) x]
  simp only [Fintype.univ_bool,Finset.sum_insert (by simp : true∉({false}:Finset Bool)),Finset.sum_singleton,Nat.add_comm]

theorem canonicalRecolour_root_degree {k : ℕ} (G : StaticParityGraphType V k) (r : Bool → V → Bool) (b : Bool) :
    graphVertexDeg (canonicalRecolour G r) (Sum.inr b)=
      (∑ x,if r b x then 1 else 0)+(if decodedRootBridge G.1 then 1 else 0) := by
  unfold graphVertexDeg
  rw [Fintype.sum_sum_type]
  simp_rw [show ∀ x,canonicalRecolour G r (Sum.inr b) (Sum.inl x)=r b x from
    fun x=>congrFun (congrFun (canonicalRecolour_adjacency G r).2.1 b) x]
  cases b <;> cases hu : decodedRootBridge G.1 <;> simp [canonicalRecolour,pinnedTwoRowGraph,Fintype.univ_bool,hu]

theorem canonicalRows_allowed_self {k : ℕ} (G : StaticParityGraphType V k) (hk : k<2) :
    colourPairAllowed (parityGraphOutside G) (canonicalColourRows G.1)
      (canonicalColourRows G.1) (actualGraphRowParity k (decodedRootBridge G.1)) := by
  let r := canonicalColourRows G.1
  refine ⟨fun _=>rfl,?_,?_⟩
  · intro b
    have h := G.2.2.2.2 (Sum.inr b)
    rw [←canonicalRecolour_roundtrip G,canonicalRecolour_root_degree] at h
    cases hu : decodedRootBridge G.1 <;> simp [actualGraphRowParity,hu] at h ⊢ <;> omega
  · intro b x y hx hy hxy
    exact G.2.2.2.1 (Sum.inr b) (Sum.inl x) (Sum.inl y) hx hy ((parityGraphOutside_apply G x y) ▸ hxy)

theorem canonicalRecolour_legal {k : ℕ} (G : StaticParityGraphType V k) (hk : k<2)
    (r : Bool → V → Bool)
    (hr : colourPairAllowed (parityGraphOutside G) (canonicalColourRows G.1) r
      (actualGraphRowParity k (decodedRootBridge G.1))) :
    StaticParityGraph k (canonicalRecolour G r) := by
  let S := decodedExterior G.1 G.2.1
  let uv := decodedRootBridge G.1
  let T := rowBoolState r
  have hS := decodedExterior_loopless G.1 G.2.1
  have hs := pinnedTwoRowGraph_symm S T.2 T.1 uv
  have hZ (x : V⊕Bool) : canonicalRecolour G r x x=false := by
    cases x with
    | inr x => simp [canonicalRecolour,pinnedTwoRowGraph]
    | inl x =>
      rw [(canonicalRecolour_adjacency G r).1]
      exact parityGraphOutside_loop G x
  refine ⟨hs,hZ,?_,?_⟩
  · have hOld : triangleFreeBool (canonicalRecolour G (canonicalColourRows G.1)) :=
      (canonicalRecolour_roundtrip G).symm ▸ G.2.2.2.1
    have hc := (pinned_two_row_triangle_free_iff S _ _ uv hS).mp hOld
    apply (pinned_two_row_triangle_free_iff S _ _ uv hS).mpr
    refine ⟨hc.1,Finset.disjoint_left.mpr ?_,?_⟩
    · intro e he hf
      refine Sym2.inductionOn e (fun x y hxy hp=>?_) he hf
      have hE : parityGraphOutside G x y=true := by simpa [parityGraphOutside,S,outsideGraphOfSet] using hxy
      rcases Finset.mem_union.mp hp with h|h
      · obtain ⟨hx,hy,_⟩ := (rowForbidden_mk T.2 x y).mp h
        exact hr.2.2 true x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hE
      · obtain ⟨hx,hy,_⟩ := (rowForbidden_mk T.1 x y).mp h
        exact hr.2.2 false x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hE
    · intro hUV
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have hh := hr.1 x
      have hx' : r true x=true := (Finset.mem_filter.mp hx).2
      have hy' : r false x=true := (Finset.mem_filter.mp hy).2
      have hF : canonicalColourRows G.1 false x=true := by
        cases h : canonicalColourRows G.1 false x <;> cases h' : canonicalColourRows G.1 true x <;>
          simp [hx',hy',h,h'] at hh ⊢
      have hT : canonicalColourRows G.1 true x=true := by
        cases h : canonicalColourRows G.1 false x <;> cases h' : canonicalColourRows G.1 true x <;>
          simp [hx',hy',h,h'] at hh ⊢
      exact Finset.disjoint_left.mp (hc.2.2 hUV) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hF⟩)
  · intro x
    cases x with
    | inl x =>
      rw [canonicalRecolour_ext_degree,show canonicalSpokeMass r x=canonicalSpokeMass (canonicalColourRows G.1) x from hr.1 x,
        ←canonicalRecolour_ext_degree,canonicalRecolour_roundtrip]
      exact G.2.2.2.2 _
    | inr b =>
      rw [canonicalRecolour_root_degree,Nat.add_mod,hr.2.1 b]
      rw [show ((if decodedRootBridge G.1 then 1 else 0):ℕ)%2 = (if decodedRootBridge G.1 then 1 else 0) by
        cases decodedRootBridge G.1 <;> decide]
      exact actualGraphRowParity_add_bridge k hk uv

noncomputable def canonicalRecolourGraph {k : ℕ} (G : StaticParityGraphType V k) (hk : k<2)
    (r : Bool → V → Bool)
    (hr : colourPairAllowed (parityGraphOutside G) (canonicalColourRows G.1) r
      (actualGraphRowParity k (decodedRootBridge G.1))) : StaticParityGraphType V k :=
  ⟨canonicalRecolour G r,canonicalRecolour_legal G hk r hr⟩

theorem canonicalRecolourGraph_same_count {k : ℕ} (G : StaticParityGraphType V k) (hk : k<2)
    (r : Bool → V → Bool)
    (hr : colourPairAllowed (parityGraphOutside G) (canonicalColourRows G.1) r
      (actualGraphRowParity k (decodedRootBridge G.1))) :
    staticGraphEdgeCount (canonicalRecolourGraph G hk r hr)=staticGraphEdgeCount G := by
  let H := canonicalRecolourGraph G hk r hr
  let r₀ := canonicalColourRows G.1
  have h : (∑ x,graphVertexDeg H.1 x)=(∑ x,graphVertexDeg G.1 x) := by
    change (∑ x,graphVertexDeg (canonicalRecolour G r) x)=_
    rw [←canonicalRecolour_roundtrip G,Fintype.sum_sum_type,Fintype.sum_sum_type]
    congr 1
    · apply Finset.sum_congr rfl
      intro x _
      rw [canonicalRecolour_ext_degree,canonicalRecolour_ext_degree]
      exact congrArg _ (hr.1 x)
    · simp_rw [canonicalRecolour_root_degree,Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm (s:=(Finset.univ:Finset Bool)),Finset.sum_comm (s:=(Finset.univ:Finset Bool))]
      apply Finset.sum_congr rfl
      intro x _
      simp only [Fintype.univ_bool,Finset.sum_insert (by simp : true∉({false}:Finset Bool)),Finset.sum_singleton,Nat.add_comm]
      simpa only [Nat.add_comm] using hr.1 x
  rw [bool_degree_sum_edges H.1 H.2.1 H.2.2.1,bool_degree_sum_edges G.1 G.2.1 G.2.2.1] at h
  exact Fin.ext (by change (allFullHost H.1 H.2.1).card=(allFullHost G.1 G.2.1).card; omega)

noncomputable def canonicalColourKey {k : ℕ} (G : StaticParityGraphType V k) :=
  (parityGraphOutside G,decodedRootBridge G.1,canonicalSpokeMass (canonicalColourRows G.1),staticGraphEdgeCount G)

noncomputable def canonicalColourFibreEquiv {k : ℕ} (hk : k<2) (G : StaticParityGraphType V k) :
    {r // colourPairAllowed (parityGraphOutside G) (canonicalColourRows G.1) r
      (actualGraphRowParity k (decodedRootBridge G.1))} ≃
      {H : StaticParityGraphType V k // canonicalColourKey H=canonicalColourKey G} where
  toFun r := ⟨canonicalRecolourGraph G hk r.1 r.2,by
    let H := canonicalRecolourGraph G hk r.1 r.2
    have hA : parityGraphOutside H=parityGraphOutside G := by
      funext x y
      rw [parityGraphOutside_apply H x y]
      exact (canonicalRecolour_adjacency G r.1).1 x y
    have hUV : decodedRootBridge H.1=decodedRootBridge G.1 := (canonicalRecolour_adjacency G r.1).2.2
    have hRows : canonicalColourRows H.1=r.1 := (canonicalRecolour_adjacency G r.1).2.1
    have hSpoke : canonicalSpokeMass r.1=canonicalSpokeMass (canonicalColourRows G.1) := funext r.2.1
    change (parityGraphOutside H,decodedRootBridge H.1,canonicalSpokeMass (canonicalColourRows H.1),staticGraphEdgeCount H)=_
    rw [hA,hUV,hRows,hSpoke,canonicalRecolourGraph_same_count]
    rfl⟩
  invFun H := ⟨canonicalColourRows H.1.1,by
    have hA := congrArg Prod.fst H.2
    have hUV := congrArg (fun key=>key.2.1) H.2
    have hSpoke := congrArg (fun key=>key.2.2.1) H.2
    have hh := canonicalRows_allowed_self H.1 hk
    exact ⟨congrFun hSpoke,by
      have hUV' : decodedRootBridge H.1.1=decodedRootBridge G.1 := hUV
      rw [←hUV']
      exact hh.2.1,by
      have hA' : parityGraphOutside H.1=parityGraphOutside G := hA
      rw [←hA']
      exact hh.2.2⟩⟩
  left_inv r := Subtype.ext ((canonicalRecolour_adjacency G r.1).2.1)
  right_inv H := by
    apply Subtype.ext
    apply Subtype.ext
    have hA := congrArg Prod.fst H.2
    have hUV := congrArg (fun key=>key.2.1) H.2
    have he : decodedExterior H.1.1 H.1.2.1=decodedExterior G.1 G.2.1 := by
      rw [←allFullHost_parityGraphOutside H.1,←allFullHost_parityGraphOutside G]
      have ha : parityGraphOutside H.1=parityGraphOutside G := hA
      have hcon (A B : V → V → Bool) (hs : ∀ x y,A x y=A y x) (ht : ∀ x y,B x y=B y x)
          (he : A=B) : allFullHost A hs=allFullHost B ht := by subst B; rfl
      exact hcon _ _ _ _ ha
    change canonicalRecolour G (canonicalColourRows H.1.1)=H.1.1
    unfold canonicalRecolour
    have huv : decodedRootBridge H.1.1=decodedRootBridge G.1 := hUV
    rw [←he,←huv]
    exact canonicalRecolour_roundtrip H.1

noncomputable def canonicalColourRoster {k : ℕ} (G : StaticParityGraphType V k) : Finset (StaticParityGraphType V k) := by
  classical
  exact Finset.univ.filter (fun H=>canonicalColourKey H=canonicalColourKey G)

theorem canonicalColour_fibre_exact {k : ℕ} (G : StaticParityGraphType V k) (hk : k<2)
    (f : (Bool → V → Bool) → ℝ) :
    (∑ H∈canonicalColourRoster G,f (canonicalColourRows H.1))=
      pairColourE (parityGraphOutside G) (canonicalColourRows G.1)
        (actualGraphRowParity k (decodedRootBridge G.1)) f*((canonicalColourRoster G).card:ℝ) := by
  classical
  let A := parityGraphOutside G
  let r₀ := canonicalColourRows G.1
  let p := actualGraphRowParity k (decodedRootBridge G.1)
  let good (r : Bool → V → Bool) := colourPairAllowed A r₀ r p
  let F := canonicalColourRoster G
  let e := canonicalColourFibreEquiv hk G
  have hi (g : (Bool → V → Bool) → ℝ) :
      (∑ r,pairColourIndicator A r₀ r p*g r) = ∑ r : {r // good r},g r.1 := by
    unfold pairColourIndicator
    rw [←sum_real_indicator_as_subtype good]
    apply Finset.sum_congr rfl
    intro r _
    change (if good r then 1 else 0)*g r=(if good r then g r else 0)
    split <;> simp
  have hEq (g : (Bool → V → Bool) → ℝ) :
      (∑ H∈F,g (canonicalColourRows H.1))=∑ r : {r // good r},g r.1 := by
    calc
      _ = ∑ H : {H : StaticParityGraphType V k // canonicalColourKey H=canonicalColourKey G},
          g (canonicalColourRows H.1.1) :=
        Finset.sum_subtype (p:=fun H=>canonicalColourKey (k:=k) H=canonicalColourKey G) _
          (fun H=>by simp [F,canonicalColourRoster]) (fun H=>g (canonicalColourRows H.1))
      _ = ∑ r : {r // good r},g (canonicalColourRows (e r).1.1) :=
        (e.sum_comp (fun H=>g (canonicalColourRows H.1.1))).symm
      _ = _ := Finset.sum_congr rfl (fun r _=>congrArg g (canonicalRecolour_adjacency G r.1).2.1)
  have hCard : (F.card:ℝ)=∑ r,pairColourIndicator A r₀ r p := by
    rw [←show (∑ _H∈F,(1:ℝ))=F.card by simp,←show
      (∑ r,pairColourIndicator A r₀ r p*(1:ℝ))=∑ r,pairColourIndicator A r₀ r p by simp,hEq (fun _=>1),hi]
  have hPos : 0<F.card := Finset.card_pos.mpr ⟨G,by simp [F,canonicalColourRoster]⟩
  have hN : (F.card:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hPos)
  change (∑ H∈F,f (canonicalColourRows H.1))=pairColourE A r₀ p f*(F.card:ℝ)
  unfold pairColourE
  rw [hEq,hi,←hCard,div_mul_cancel₀ _ hN]

noncomputable def canonicalCrossPayoff {k : ℕ} (G : StaticParityGraphType V k) : ℝ :=
  let A := parityGraphOutside G
  let r := canonicalColourRows G.1
  rowCrossPayoff (literalRowComponent A r (parityGraphOutside_sym G) (parityGraphOutside_loop G))
    (reducedSamplePairWeight A (physicalColorCenter G.1)) r

theorem canonicalCrossPayoff_freeze {k : ℕ} (hk : k<2) (G H : StaticParityGraphType V k)
    (hKey : canonicalColourKey H=canonicalColourKey G) :
    canonicalCrossPayoff H =
      rowCrossPayoff (literalRowComponent (parityGraphOutside G) (canonicalColourRows G.1)
        (parityGraphOutside_sym G) (parityGraphOutside_loop G))
        (reducedSamplePairWeight (parityGraphOutside G) (physicalColorCenter G.1)) (canonicalColourRows H.1) := by
  let A := parityGraphOutside G
  let r₀ := canonicalColourRows G.1
  let r := canonicalColourRows H.1
  have hGeo : parityGraphOutside H=A := congrArg Prod.fst hKey
  have hM : staticGraphEdgeCount H=staticGraphEdgeCount G := congrArg (fun key=>key.2.2.2) hKey
  have hAllowed : colourPairAllowed A r₀ r (actualGraphRowParity k (decodedRootBridge G.1)) :=
    ((canonicalColourFibreEquiv hk G).symm ⟨H,hKey⟩).2
  have hColor := staticColorCenter_same_M H G hM
  unfold canonicalCrossPayoff
  dsimp only
  rw [hColor]
  have hComp : literalRowComponent (parityGraphOutside H) r (parityGraphOutside_sym H) (parityGraphOutside_loop H)=
      literalRowComponent A r₀ (parityGraphOutside_sym G) (parityGraphOutside_loop G) := by
    have hlit (B : V → V → Bool) (hs : ∀ x y,B x y=B y x) (hl : ∀ x,B x x=false) (he : B=A) :
        literalRowComponent B r hs hl=literalRowComponent A r (parityGraphOutside_sym G) (parityGraphOutside_loop G) := by
      subst B
      rfl
    exact (hlit _ _ _ hGeo).trans
      (literalRowComponent_eq_of_support A r₀ r _ _ (allowedRows_same_xor_support A r₀ r _ hAllowed))
  rw [hComp,hGeo]

structure CanonicalColourVarianceGate {k : ℕ} (B χ : ℝ) (G : StaticParityGraphType V k) : Prop where
  weight : ∀ xy,xy.1∈xorRowsSupport (canonicalColourRows G.1) →
    xy.2∈xorRowsSupport (canonicalColourRows G.1) → xy.1≠xy.2 →
    |reducedSamplePairWeight (parityGraphOutside G) (physicalColorCenter G.1) xy|≤B
  sus : restrictedComponentSquareMass (xorRowsSupport (canonicalColourRows G.1))
    (literalRowComponent (parityGraphOutside G) (canonicalColourRows G.1)
      (parityGraphOutside_sym G) (parityGraphOutside_loop G))≤χ

theorem canonicalColour_fibre_second_bound {k : ℕ} (G : StaticParityGraphType V k) (hk : k<2)
    (B χ : ℝ) (hB : 0≤B) (h : CanonicalColourVarianceGate B χ G) :
    (∑ H∈canonicalColourRoster G,(canonicalCrossPayoff H)^2)≤
      (8*B^2*χ^2)*((canonicalColourRoster G).card:ℝ) := by
  let A := parityGraphOutside G
  let r := canonicalColourRows G.1
  let W := zeroDiagonalWeight (reducedSamplePairWeight A (physicalColorCenter G.1))
  let C := literalRowComponent A r (parityGraphOutside_sym G) (parityGraphOutside_loop G)
  let f (q : Bool → V → Bool) := (rowCrossPayoff C W q)^2
  have hEq : (∑ H∈canonicalColourRoster G,(canonicalCrossPayoff H)^2)=
      ∑ H∈canonicalColourRoster G,f (canonicalColourRows H.1) := by
    apply Finset.sum_congr rfl
    intro H hH
    have hK : canonicalColourKey H=canonicalColourKey G := (Finset.mem_filter.mp hH).2
    unfold f W
    rw [rowCrossPayoff_zeroDiagonal,canonicalCrossPayoff_freeze hk G H hK]
  rw [hEq,canonicalColour_fibre_exact G hk f]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have hSize (j : V) : restrictedComponentSize (xorRowsSupport r) C j≤(Fintype.card V:ℝ) := by
    unfold restrictedComponentSize
    exact_mod_cast Finset.card_le_univ _
  have hVar := (literal_rowCross_arbitrary_parity A r _ (canonicalRows_allowed_self G hk)
    (parityGraphOutside_sym G) (parityGraphOutside_loop G) W B (Fintype.card V) hB (Nat.cast_nonneg _)
    (fun xy h1 h2=>zeroDiagonalWeight_bound _ xy B hB (h.weight xy h1 h2)) hSize).2
  refine hVar.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by unfold restrictedComponentSquareMass; positivity) h.sus _

theorem staticCommon_canonical_colour_second {k : ℕ} (hk : k<2)
    (B χ : ℝ) (hB : 0≤B)
    (P : StaticParityGraphType V k → ℝ) (hP : ∀ G,0≤P G) (hTot : ∑ G,P G≤1)
    (kept : StaticParityGraphType V k → Bool)
    (hKeep : ∀ G,kept G=true→CanonicalColourVarianceGate B χ G) :
    staticCommonGatedMoment P kept (fun G=>(canonicalCrossPayoff G)^2)≤8*B^2*χ^2 := by
  classical
  let O := canonicalColourKey (V:=V) (k:=k)
  let Key := Set.range O
  letI : Fintype Key := Fintype.ofFinite _
  let observe (G : StaticParityGraphType V k) : Key := ⟨O G,G,rfl⟩
  let Q := fun key : Key=>uniformMatchingSection staticGraphEdgeCount P key.1.2.2.2
  let visible := fun key=>decide (∃ G : StaticParityGraphType V k, observe G=key ∧ CanonicalColourVarianceGate B χ G)
  have hTotal : (∑ G,Q (observe G))≤1 := by
    change (∑ G,uniformMatchingSection staticGraphEdgeCount P (staticGraphEdgeCount G))≤1
    exact (uniformMatchingSection_total staticGraphEdgeCount P).trans_le hTot
  have hb := common_observation_weighted_moment observe P Q kept visible (fun G=>(canonicalCrossPayoff G)^2) _
    (fun _=>uniformMatchingSection_nonneg staticGraphEdgeCount P hP _) (fun _=>sq_nonneg _)
    (show 0≤8*B^2*χ^2 by positivity) hTotal ?_ ?_
  · unfold staticCommonGatedMoment
    refine le_trans (le_of_eq ?_) hb
    apply Finset.sum_congr rfl
    intro G _
    cases hG : kept G <;> simp [hG,Q,observe,O,canonicalColourKey,staticCommonMass]
  · intro key hk'
    obtain ⟨G,hKey,hG⟩ := of_decide_eq_true hk'
    subst key
    have hF : (Finset.univ.filter (fun H=>observe H=observe G))=canonicalColourRoster G := by
      ext H
      simp [observe,O,Subtype.ext_iff,canonicalColourRoster]
    rw [hF]
    exact canonicalColour_fibre_second_bound G hk B χ hB hG
  · intro G hG
    exact decide_eq_true ⟨G,rfl,hKeep G hG⟩

end JSP960.BookPrivateCavity.SameM

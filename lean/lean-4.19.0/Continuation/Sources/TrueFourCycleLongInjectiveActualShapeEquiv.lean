module

public import TrueFourCycleLongInjectiveShapeDecodeUnique
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem longInjective_all_native_has_shape_key
    (N d k B L J a b : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hSort : ∀ f∈G.toFinset,f.1<f.2)
    (hB : B≤k) (hJ : k+1+a+b≤J) (hD : J<d) (hOut : L<a∨L<b) (hLong : 2≤a+b)
    (z : LongInjectiveAllNative N d a b k G e) :
    ∃ x : LongInjectiveShapeKey N k a b G e hComp hSort,longInjectiveShapeDecodes x z := by
  let T := liveProposals (physicalCompleteOffers N) G
  let hw : ∀ t∈T,Eligible G t := fun _ ht=>(mem_filter.mp ht).2
  let D := z.2.2.val
  obtain ⟨F,v,hτ,hZ⟩ := longInjective_native_extracts_frame N d a b k G e D z.1 ⟨z.2,rfl⟩ hLong
  let U := fun τ : CutFace T=>LongInjectiveFixedTrunkFibre N d a b k G τ.val e D
  have hSig : (⟨v.1,v.2.val⟩ : Σ τ : CutFace T,U τ)=⟨z.1,⟨z.2,rfl⟩⟩ :=
    Sigma.ext hτ hZ
  have hNative : (⟨v.1,v.2.val.val⟩ : LongInjectiveAllNative N d a b k G e)=z :=
    congrArg (fun p : Σ τ : CutFace T,U τ=> (⟨p.1,p.2.val⟩ :
      LongInjectiveAllNative N d a b k G e)) hSig
  obtain ⟨P,hDec⟩ := v.2.property.2
  have hDecSaved := hDec
  have hPaths := longInjective_fixed_frame_native_to_path F d a b v P hDec
  have hFull := longInjective_native_full_left_allowed N d k B L J a b G base v.1.val e
    (fun f=>(hSort f.val f.property).le) hComp hB hJ hD hOut v.2.val.val
  rw [v.2.val.property] at hFull
  let W := longInjectiveForwardOfReverse D
  have hF := (longInjective_native_frame_counted_trunk F d a b (hSort e.val e.property) v hFull).2
  have hA := (degree_gate_allowed_word_append T e.val none W v.2.val.val.1.val.val.2.1.1).mp hFull
  have hEnd := off_native_decorated_raw_end hw _ e F.pivot
    (off_native_trunk_chain_reverse hw D F.pivot e F.trunkChain)
  obtain ⟨A,C,hLeft,_,_,_,_,_,_,_,_,_,_⟩ := hDec
  change degreeGateWordEnd e.val W=F.pivot.val at hEnd
  rw [hEnd,hLeft] at hA
  have hBirth : F.birth.val∈degreeGateFirstOffers T F.pivot.val (degreeGateWordLast none W) :=
    mem_filter.mpr ⟨hA.2.1,hA.2.2.1,hA.2.2.2.1⟩
  have hFv : F.pivot∈physicalFace G T hw F.birth :=
    (mem_physicalFace G T hw F.birth F.pivot).mpr (mem_faceEdges.mpr F.pivotInBirth)
  have hNo := (longInjective_original_noBad_iff F.pivot (faceVerts F.birth.val)
    (D.map OffNativeTrunkStep.move)).mpr ⟨F.trunkNodup,F.trunkAvoidsBirth⟩
  let t : LongInjectivePhysicalCountedTrunk N k G e :=
    ⟨F.pivot,F.birth,D,F.trunkLength,F.trunkChain,hFv,hNo,hA.1,hBirth⟩
  let q : ↥(longInjectiveActualForkRoles t.pivot.val t.birth.val) :=
    ⟨(edge F.anchor F.leftStart,edge F.anchor F.rightStart,F.anchor),hF⟩
  let F' := t.frame hComp hSort q
  have hx : F.leftStart≠F.anchor := (hPaths.2.2.2.1 _ (by simp)).2.1
  have hy : F.rightStart≠F.anchor := (hPaths.2.2.2.2.1 _ (by simp)).2.1
  have hFF : F'=F := longInjective_frame_eq_of_readout F' F rfl rfl rfl
    (offEndpoint_of_spoke F.anchor F.leftStart hx.symm)
    (offEndpoint_of_spoke F.anchor F.rightStart hy.symm)
  let x : LongInjectiveShapeKey N k a b G e hComp hSort := ⟨t,q,⟨P,(congrArg (fun R : LongInjectiveFixedFrame N k G e D => R.Paths a b P) hFF).mpr hPaths⟩⟩
  refine ⟨x,?_⟩
  rw [←hNative]
  exact ⟨v.2.val.property,v.2.property.1,(congrArg (fun R : LongInjectiveFixedFrame N k G e D =>
    longInjectiveLocalDecodes a b v.2.val.val.1.val.val (R.geom P)) hFF).mpr hDecSaved⟩

/-- Exact global finite equivalence for the actual original ordered
shape. This is the replacement of the previous conditional
"same multiplicities" input; it is separate from concentration
and from the empty-common-history bin. -/
def longInjective_actual_shape_key_equiv
    (N d k B L J a b : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hSort : ∀ f∈G.toFinset,f.1<f.2)
    (hB : B≤k) (hJ : k+1+a+b≤J) (hD : J<d) (hOut : L<a∨L<b) (hLong : 2≤a+b) :
    LongInjectiveShapeKey N k a b G e hComp hSort ≃
      ↥(longInjectiveActualAllTypeShape N d k B L J a b G base e (fun f=>(hSort f.val f.property).le)) := by
  let X := LongInjectiveShapeKey N k a b G e hComp hSort
  let Z := LongInjectiveAllNative N d a b k G e
  have hf (x : X) : ∃ z : Z,longInjectiveShapeDecodes x z :=
    longInjective_shape_key_has_native N d k a b G e hComp hSort hLong (by omega) (by omega) x
  let enc (x : X) : Z := Classical.choose (hf x)
  have hEnc (x : X) : longInjectiveShapeDecodes x (enc x) := Classical.choose_spec (hf x)
  have hBij : Function.Bijective enc := by
    constructor
    · intro x x' h
      exact longInjective_shape_decodes_key_unique hLong x x' (enc x) (hEnc x) (h.symm ▸ hEnc x')
    · intro z
      obtain ⟨x,hx⟩ := longInjective_all_native_has_shape_key N d k B L J a b G base e
        hComp hSort hB hJ hD hOut hLong z
      exact ⟨x,longInjective_shape_decodes_native_unique x _ _ (hEnc x) hx⟩
  exact (Equiv.ofBijective enc hBij).trans
    (longInjective_actual_all_type_sigma_equiv N d k B L J a b G base e _ hComp hB hJ hD hOut)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleLongInjectiveFixedFrameInverse
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem longInjective_fixed_frame_native_unique {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F : LongInjectiveFixedFrame N k G e D) (d a b : ℕ)
    (z w : F.Native d a b) (P : List ℕ×List ℕ)
    (hz : longInjectiveLocalDecodes a b z.2.val.val.1.val.val (F.geom P))
    (hw : longInjectiveLocalDecodes a b w.2.val.val.1.val.val (F.geom P)) :
    z=w := by
  obtain ⟨A,B,hL,hR,_,_,_,_,_,_,hA,hB,hS⟩ := hz
  obtain ⟨A',B',hL',hR',_,_,_,_,_,_,hA',hB',hS'⟩ := hw
  have hAe := longInjective_arm_read_injective _ _ _ A A' hA hA'
  have hBe := longInjective_arm_read_injective _ _ _ B B' hB hB'
  have hMark := offer_eq_of_verts_eq (hS.trans hS'.symm)
  have hτ : z.1=w.1 := Subtype.ext
    (z.2.val.val.1.property.2.symm.trans (hMark.trans w.2.val.val.1.property.2))
  have hObj : z.2.val.val.1.val.val=w.2.val.val.1.val.val :=
    Prod.ext (z.2.property.1.trans w.2.property.1.symm)
      (Prod.ext (Prod.ext (hL.trans (hAe ▸ hL'.symm)) (hR.trans (hBe ▸ hR'.symm))) hMark)
  rcases z with ⟨τ,⟨⟨⟨p,⟨X,hX⟩⟩,hD⟩,hp⟩⟩
  rcases w with ⟨τ',⟨⟨⟨p',⟨Y,hY⟩⟩,hD'⟩,hp'⟩⟩
  dsimp only at hτ hObj hD hD'
  subst τ'
  have hPort : p=p' := Subtype.ext (Subtype.ext hObj)
  subst p'
  subst X
  subst Y
  rfl

/-- A fixed genuine physical frame has exactly the original compatible
records encoded by its ordered protected paths. The closing offer is
included in the dependent record, and there is no additional seam or
ordering multiplicity. -/
def longInjective_fixed_frame_equiv {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F : LongInjectiveFixedFrame N k G e D) (d a b : ℕ)
    (hLong : 2≤a+b) (hD₁ : a+1<d) (hD₂ : b+1<d) :
    {P : List ℕ×List ℕ // F.Paths a b P} ≃ F.Native d a b := by
  let fromPath (P : {P : List ℕ×List ℕ // F.Paths a b P}) :=
    Classical.choose (longInjective_fixed_frame_path_to_native F d a b hLong hD₁ hD₂ P.val P.property)
  have fromPath_spec (P : {P : List ℕ×List ℕ // F.Paths a b P}) :=
    Classical.choose_spec (longInjective_fixed_frame_path_to_native F d a b hLong hD₁ hD₂ P.val P.property)
  let labels (z : F.Native d a b) := Classical.choose z.2.property.2
  have labels_spec (z : F.Native d a b) := Classical.choose_spec z.2.property.2
  let fromNative (z : F.Native d a b) : {P : List ℕ×List ℕ // F.Paths a b P} :=
    ⟨labels z,longInjective_fixed_frame_native_to_path F d a b z (labels z) (labels_spec z)⟩
  refine ⟨fromPath,fromNative,?_,?_⟩
  · intro P
    apply Subtype.ext
    let z := fromPath P
    obtain ⟨Q,_,hU⟩ := longInjective_actual_local_decode_unique N d a b G _
      z.2.val.val.1.property.1 hLong
    have hG : F.geom (labels z)=F.geom P.val :=
      (hU _ (labels_spec z)).trans (hU _ (fromPath_spec P)).symm
    exact Prod.ext (congrArg LongInjectiveLocalGeometry.leftLabels hG)
      (congrArg LongInjectiveLocalGeometry.rightLabels hG)
  · intro z
    exact longInjective_fixed_frame_native_unique F d a b _ z (labels z)
      (fromPath_spec (fromNative z)) (labels_spec z)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

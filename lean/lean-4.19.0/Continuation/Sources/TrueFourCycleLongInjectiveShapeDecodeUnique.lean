module

public import TrueFourCycleLongInjectiveShapeAllowed
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def LongInjectiveAllNative (N d a b k : ℕ) (G : Graph) (e : CutEdge G) :=
  Σ τ : CutFace (liveProposals (physicalCompleteOffers N) G),
    OffShortNativeCompatibleSigma N d a b k G τ.val e

def longInjectiveShapeDecodes
    {N d k a b : ℕ} {G : Graph} {e : CutEdge G}
    {hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset}
    {hSort : ∀ f∈G.toFinset,f.1<f.2}
    (x : LongInjectiveShapeKey N k a b G e hComp hSort) (z : LongInjectiveAllNative N d a b k G e) : Prop :=
  z.2.2.val=x.1.word ∧ z.2.1.val.val.1=x.1.pivot.val ∧
    longInjectiveLocalDecodes a b z.2.1.val.val ((x.1.frame hComp hSort x.2.1).geom x.2.2.val)

theorem longInjective_shape_decodes_native_unique
    {N d k a b : ℕ} {G : Graph} {e : CutEdge G}
    {hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset}
    {hSort : ∀ f∈G.toFinset,f.1<f.2}
    (x : LongInjectiveShapeKey N k a b G e hComp hSort) (z z' : LongInjectiveAllNative N d a b k G e)
    (hz : longInjectiveShapeDecodes x z) (hz' : longInjectiveShapeDecodes x z') : z=z' := by
  let F := x.1.frame hComp hSort x.2.1
  let v : F.Native d a b := ⟨z.1,⟨⟨z.2,hz.1⟩,hz.2.1,⟨x.2.2.val,hz.2.2⟩⟩⟩
  let v' : F.Native d a b := ⟨z'.1,⟨⟨z'.2,hz'.1⟩,hz'.2.1,⟨x.2.2.val,hz'.2.2⟩⟩⟩
  exact congrArg (fun w : F.Native d a b => (⟨w.1,w.2.val.val⟩ :
    LongInjectiveAllNative N d a b k G e))
    (longInjective_fixed_frame_native_unique F d a b v v' x.2.2.val hz.2.2 hz'.2.2)

theorem longInjective_shape_decodes_key_unique
    {N d k a b : ℕ} {G : Graph} {e : CutEdge G}
    {hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset}
    {hSort : ∀ f∈G.toFinset,f.1<f.2}
    (hLong : 2≤a+b) (x x' : LongInjectiveShapeKey N k a b G e hComp hSort)
    (z : LongInjectiveAllNative N d a b k G e)
    (h : longInjectiveShapeDecodes x z) (h' : longInjectiveShapeDecodes x' z) : x=x' := by
  rcases x with ⟨t,q,P⟩
  rcases x' with ⟨t',q',P'⟩
  let F := t.frame hComp hSort q
  let F' := t'.frame hComp hSort q'
  obtain ⟨c,_,hU⟩ := longInjective_actual_local_decode_unique N d a b G z.2.1.val.val
    z.2.1.property.1 hLong
  have hG : F.geom P.val=F'.geom P'.val :=
    (hU _ h.2.2).trans (hU _ h'.2.2).symm
  have hB : t.birth=t'.birth := Subtype.ext (congrArg LongInjectiveLocalGeometry.birth hG)
  have hT : t=t' := LongInjectiveCountedTrunk.ext
    (Subtype.ext (h.2.1.symm.trans h'.2.1)) hB (h.1.symm.trans h'.1)
  subst t'
  have hq : q=q' := Subtype.ext (by
    calc
      q.val = (edge F.anchor F.leftStart,edge F.anchor F.rightStart,F.anchor) :=
        (longInjective_role_choice_frame_recovers t hComp hSort q).symm
      _ = (edge F'.anchor F'.leftStart,edge F'.anchor F'.rightStart,F'.anchor) := by
        have ha := congrArg LongInjectiveLocalGeometry.anchor hG
        have hL := congrArg LongInjectiveLocalGeometry.leftStart hG
        have hR := congrArg LongInjectiveLocalGeometry.rightStart hG
        change F.anchor=F'.anchor at ha
        change F.leftStart=F'.leftStart at hL
        change F.rightStart=F'.rightStart at hR
        rw [ha,hL,hR]
      _ = q'.val := longInjective_role_choice_frame_recovers t hComp hSort q')
  subst q'
  have hP : P=P' := Subtype.ext (Prod.ext
    (congrArg LongInjectiveLocalGeometry.leftLabels hG)
    (congrArg LongInjectiveLocalGeometry.rightLabels hG))
  subst P'
  rfl

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

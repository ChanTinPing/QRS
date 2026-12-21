module

public import TrueFourCycleIndependentOffShortLiteralWordGlue
public import BookPrivateCavitySameMStaticTrueDegreeGateForkTrunk
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

structure OffShortRawParts where
  earlier : DegreeGateWord
  terminal : Offer
  leftStart : Edge
  rightStart : Edge
  left : DegreeGateWord
  right : DegreeGateWord

def OffShortRawParts.leftWord (D : OffShortRawParts) : DegreeGateWord :=
  D.earlier++[(D.terminal,D.leftStart)]++D.left

def OffShortRawParts.rightWord (D : OffShortRawParts) : DegreeGateWord :=
  D.earlier++[(D.terminal,D.rightStart)]++D.right

/-- The last shared positive occurrence shares the real offer, not
necessarily the selected outgoing child. Retain both children. -/
theorem off_short_native_raw_parts_exist (W V : DegreeGateWord) (k : ℕ)
    (h : DegreeGateSharedIndex W V k) :
    ∃ D : OffShortRawParts,
      D.earlier.length=k ∧ D.leftWord=W ∧ D.rightWord=V := by
  obtain ⟨hW,hV,hEq⟩ := h
  have hPrefix : W.take k=V.take k := congrArg Prod.fst hEq
  have hτ : W[k].1=V[k].1 := congrArg Prod.snd hEq
  let D : OffShortRawParts := ⟨W.take k,W[k].1,W[k].2,V[k].2,W.drop (k+1),V.drop (k+1)⟩
  refine ⟨D,by simp [D,Nat.min_eq_left hW.le],?_,?_⟩
  · change (W.take k++[(W[k].1,W[k].2)])++W.drop (k+1)=W
    rw [Prod.eta,List.append_assoc]
    change W.take k++W[k]::W.drop (k+1)=W
    rw [←List.drop_eq_getElem_cons hW,List.take_append_drop]
  · change (W.take k++[(W[k].1,V[k].2)])++V.drop (k+1)=V
    rw [hPrefix,hτ,Prod.eta,List.append_assoc]
    change V.take k++V[k]::V.drop (k+1)=V
    rw [←List.drop_eq_getElem_cons hV,List.take_append_drop]

theorem off_short_native_raw_parts_unique (D E : OffShortRawParts)
    (hLen : D.earlier.length=E.earlier.length)
    (hL : D.leftWord=E.leftWord) (hR : D.rightWord=E.rightWord) :
    D=E := by
  have hp := congrArg (List.take D.earlier.length) hL
  unfold OffShortRawParts.leftWord at hp
  simp only [List.append_assoc,List.take_left] at hp
  rw [hLen,List.take_left] at hp
  have hLeft := congrArg (List.drop D.earlier.length) hL
  have hRight := congrArg (List.drop D.earlier.length) hR
  unfold OffShortRawParts.leftWord at hLeft
  unfold OffShortRawParts.rightWord at hRight
  simp only [List.append_assoc,List.drop_left,List.singleton_append] at hLeft hRight
  rw [hLen,List.drop_left] at hLeft hRight
  obtain ⟨hTL,hDB⟩ := List.cons.inj hLeft
  obtain ⟨hTR,hEB⟩ := List.cons.inj hRight
  cases D
  cases E
  simp_all only [OffShortRawParts.mk.injEq,Prod.mk.injEq]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

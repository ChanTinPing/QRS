module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPlanOfFn
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_fin_embedding_from_labels (N s u v : ℕ) (L : List ℕ)
    (hLen : L.length=s) (hN : (u::v::L).Nodup)
    (hV : ∀ x∈u::v::L, x<N) :
    ∃ I : DegreeGatePlanLabels N s, Function.Injective I ∧
      List.ofFn (fun i=>(I i).val)=u::v::L ∧
      Finset.univ.image (fun i=>(I i).val)=(u::v::L).toFinset := by
  let Z := u::v::L
  have hZ : Z.length=s+2 := by simp [Z,hLen]
  have hi (i : Fin (s+2)) : i.val<Z.length := hZ.symm ▸ i.isLt
  let I (i : Fin (s+2)) : Fin N := ⟨Z[i.val]'(hi i),hV _ (List.getElem_mem (hi i))⟩
  have hI : Function.Injective I := by
    intro i j h
    have H : Z[i.val]=Z[j.val] := congrArg Fin.val h
    have F : (⟨i.val,hi i⟩ : Fin Z.length)=⟨j.val,hi j⟩ :=
      (List.nodup_iff_injective_getElem.mp hN) H
    exact Fin.ext (congrArg (fun z : Fin Z.length => z.val) F)
  have hOF : List.ofFn (fun i=>(I i).val)=Z := by
    apply List.ext_getElem
    · simpa using hZ.symm
    · intro i hI hZ
      rw [List.getElem_ofFn]
  refine ⟨I,hI,hOF,?_⟩
  change Finset.univ.image (fun i=>(I i).val)=Z.toFinset
  rw [←hOF]
  ext x
  simp only [mem_image,mem_univ,true_and,List.mem_toFinset,List.mem_ofFn]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import SATEnergyGraftSelectedActualEdge
@[expose] public section

/-! A coherent half reveals its actual ordered old star: recover the
counts from depth one and each literal subtree from its indexed reads.
Thus a full rooted edge can supply the physical base of the graft,
rather than asking the edge sampler for an extra hidden bare object. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge

def recoverBareArm (s : Bool) (p : WholeHalf) : CountedReport WholeClauseHalf :=
  ⟨(actualArm p s).1,fun i=>(wholeChild (s,i.val,false) p,wholeChild (s,i.val,true) p)⟩

def recoverBareStar (p : WholeHalf) : WholeStar := (recoverBareArm true p,recoverBareArm false p)

theorem recoverBareArm_measurable (s : Bool) : Measurable (recoverBareArm s) := by
  let F : WholeHalf×ℕ→CountedReport WholeClauseHalf := fun x =>
    ⟨x.2,fun i=>(wholeChild (s,i.val,false) x.1,wholeChild (s,i.val,true) x.1)⟩
  have hF : Measurable F := by
    apply measurable_from_prod_countable_left
    intro k
    exact (measurable_sigma_mk_of k).comp (Measurable.of_eval (fun (i : Fin k) =>
      (wholeChild_measurable (s,i.val,false)).prodMk (wholeChild_measurable (s,i.val,true))))
  exact hF.comp (measurable_id.prodMk (actualArm_count_measurable s))

theorem recoverBareStar_measurable : Measurable recoverBareStar :=
  (recoverBareArm_measurable true).prodMk (recoverBareArm_measurable false)

theorem recoverBareArm_gather (p : WholeStar) (s : Bool) :
    recoverBareArm s (gatherStar p) = if s then p.1 else p.2 := by
  rcases p with ⟨⟨k,a⟩,⟨n,b⟩⟩
  cases s
  · change (⟨n,fun j=>(wholeChild (false,j.val,false) (gatherStar (⟨k,a⟩,⟨n,b⟩)),
        wholeChild (false,j.val,true) (gatherStar (⟨k,a⟩,⟨n,b⟩)))⟩ : CountedReport WholeClauseHalf)=⟨n,b⟩
    apply congrArg (Sigma.mk n)
    funext j
    exact Prod.ext (wholeChild_recovers (⟨k,a⟩,⟨n,b⟩) (false,j.val,false) j.isLt)
      (wholeChild_recovers (⟨k,a⟩,⟨n,b⟩) (false,j.val,true) j.isLt)
  · change (⟨k,fun j=>(wholeChild (true,j.val,false) (gatherStar (⟨k,a⟩,⟨n,b⟩)),
        wholeChild (true,j.val,true) (gatherStar (⟨k,a⟩,⟨n,b⟩)))⟩ : CountedReport WholeClauseHalf)=⟨k,a⟩
    apply congrArg (Sigma.mk k)
    funext j
    exact Prod.ext (wholeChild_recovers (⟨k,a⟩,⟨n,b⟩) (true,j.val,false) j.isLt)
      (wholeChild_recovers (⟨k,a⟩,⟨n,b⟩) (true,j.val,true) j.isLt)

theorem recoverBareStar_gather (p : WholeStar) : recoverBareStar (gatherStar p)=p :=
  Prod.ext (recoverBareArm_gather p true) (recoverBareArm_gather p false)

theorem recoverBareStar_law :
    MeasurePreserving recoverBareStar wholeBareLaw wholeStarLaw := by
  refine ⟨recoverBareStar_measurable,?_⟩
  rw [← wholeStar_builds_bareLaw,Measure.map_map recoverBareStar_measurable gatherStar_measurable]
  have he : recoverBareStar ∘ gatherStar=id := funext recoverBareStar_gather
  rw [he,Measure.map_id]

def recoverDeletedInput (u : BareTriple) : WholeStar×WholeClauseHalf :=
  ((recoverBareStar u.1).swap,u.2)

theorem recoverDeletedInput_measurable : Measurable recoverDeletedInput :=
  ((measurable_swap.comp recoverBareStar_measurable).comp measurable_fst).prodMk measurable_snd

theorem recoverDeletedInput_of_append (w : WholeStar×WholeClauseHalf) :
    recoverDeletedInput (appendedOppositeEdgeBare w)=w := by
  unfold recoverDeletedInput appendedOppositeEdgeBare
  rw [recoverBareStar_gather]
  rfl

#print axioms recoverBareStar_law
#print axioms recoverDeletedInput_of_append
end Response.SATModel.EnergyBridge

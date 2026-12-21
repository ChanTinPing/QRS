module

public import SATEnergyActualMarkedEdgeRoot
public import SATEnergyProductRefreshLaw
@[expose] public section

/-! Concealing one existing subtree uses an honest coordinate swap:
the branch removed from the previous record remains available but
independent of its replacement. The comparison conditional law
forgets only that coordinate of the old label. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory Filter
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def literalRefreshSwap {I X : Type} (i : I) (z : (I→X)×X) : (I→X)×X :=
  (Function.update z.1 i z.2,z.1 i)

theorem literalRefreshSwap_preserving {I X : Type} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (i : I) :
    MeasurePreserving (literalRefreshSwap i) ((Measure.pi (fun _ : I => μ)).prod μ)
      ((Measure.pi (fun _ : I => μ)).prod μ) := by
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option I => X)
  have e1 (v : Option I→X) (j : I) : (e v).1 j=v (some j) := rfl
  have e2 (v : Option I→X) : (e v).2=v none := rfl
  have es1 (p : (I→X)×X) (j : I) : e.symm p (some j)=p.1 j := by
    exact (e1 (e.symm p) j).symm.trans (congrArg (fun x => x.1 j) (e.apply_symm_apply p))
  have es2 (p : (I→X)×X) : e.symm p none=p.2 := by
    exact (e2 (e.symm p)).symm.trans (congrArg Prod.snd (e.apply_symm_apply p))
  let t := Equiv.swap (none : Option I) (some i)
  let s := MeasurableEquiv.piCongrLeft (fun _ : Option I => X) t
  let M := (Measure.pi (fun _ : I => μ)).prod μ
  let P := Measure.pi (fun _ : Option I => μ)
  have he : MeasurePreserving e.symm M P :=
    ⟨e.symm.measurable,Measure.pi_map_piOptionEquivProd (fun _ : Option I => μ)⟩
  have ht : MeasurePreserving s P P := measurePreserving_piCongrLeft
    (fun _ : Option I => μ) t
  have K : MeasurePreserving (e ∘ s ∘ e.symm) M M := he.symm.comp (ht.comp he)
  convert K using 1
  funext z
  have hs (v : Option I→X) (j : Option I) : s v j=v (t.symm j) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => X) t v (t.symm j)
    rw [Equiv.apply_symm_apply] at h
    exact h
  apply Prod.ext
  · funext j
    change Function.update z.1 i z.2 j = (e (s (e.symm z))).1 j
    rw [e1,hs]
    have ht' : t.symm=t := Equiv.symm_swap _ _
    rw [ht']
    by_cases hij : j=i
    · subst j
      rw [Function.update_self,Equiv.swap_apply_right,es2]
    · rw [Function.update_of_ne hij,Equiv.swap_apply_of_ne_of_ne
        (show some j≠none by simp) (show some j≠some i from fun h => hij (Option.some.inj h)),es1]
  · change z.1 i=(e (s (e.symm z))).2
    rw [e2,hs,show t.symm=t from Equiv.symm_swap _ _,Equiv.swap_apply_left,es1]

theorem literalRefreshSwap_condition
    {I X : Type} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (i : I)
    {outside : Set (I→X)} {oldBranchRead : Set X}
    (hO : MeasurableSet outside) (hB : MeasurableSet oldBranchRead)
    (hInvariant : ∀ z : (I→X)×X,(Function.update z.1 i z.2 ∈ outside) ↔ z.1 ∈ outside) :
    let M := (Measure.pi (fun _ : I => μ)).prod μ
    Measure.map (literalRefreshSwap i)
      (ProbabilityTheory.cond M
        ((outside ∩ ((fun a : I→X => a i) ⁻¹' oldBranchRead)) ×ˢ (Set.univ : Set X))) =
      (ProbabilityTheory.cond (Measure.pi (fun _ : I => μ)) outside).prod
        (ProbabilityTheory.cond μ oldBranchRead) := by
  let M := (Measure.pi (fun _ : I => μ)).prod μ
  have h := literalRefreshSwap_preserving μ i
  have hpre :
      literalRefreshSwap i ⁻¹' (outside ×ˢ oldBranchRead) =
        (outside ∩ ((fun a : I→X => a i) ⁻¹' oldBranchRead)) ×ˢ (Set.univ : Set X) := by
    ext x
    simp only [mem_preimage,mem_prod,mem_inter_iff,mem_univ,and_true,literalRefreshSwap,hInvariant]
  have hh : Measure.map (literalRefreshSwap i)
      (ProbabilityTheory.cond M (literalRefreshSwap i ⁻¹' (outside ×ˢ oldBranchRead))) =
        ProbabilityTheory.cond M (outside ×ˢ oldBranchRead) := by
    rw [ProbabilityTheory.cond,ProbabilityTheory.cond,
      Measure.map_smul _ h.measurable.aemeasurable,← Measure.restrict_map h.measurable (hO.prod hB),
      ← Measure.map_apply h.measurable (hO.prod hB),h.map_eq]
  rw [hpre] at hh
  exact hh.trans (cond_product_rect _ _ hO hB).symm

#print axioms literalRefreshSwap_preserving
#print axioms literalRefreshSwap_condition
end Response.SATModel.ReverseReport


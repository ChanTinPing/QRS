module

public import CriticalQueryTrueResidualSimplePathsNativePoolWindow
public import BookSingleSurvivalAllPairPool
public import BookJointSurvivalPhysicalAggregateEndpoint
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open TerminalInvariants RemovalProcess RemovalTerminalLaw BookJointSurvival BookJointSurvival.Timeline
open CodegreeMomentAssembly BookSingleSurvival.AllPairPool
open BookSingleSurvival BookSingleSurvival.IntegerCut BookPrivateCavity BookPrivateCavity.SameM
open scoped Classical
noncomputable section

theorem p3_physical_codegree_exact {N : ℕ} {g : Graph}
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (u v : Fin N) (huv : u≠v) :
    (hostHits (degreePhysicalGraph N g) u (neighbors (degreePhysicalGraph N g) v)).card=
      (allPairWedges (physicalCompleteOffers N) g (edge u.val v.val)).card := by
  rw [allPairWedges_card_eq_commonNeighbors (physicalCompleteOffers N) (range N)
    (fun _=>mem_physicalCompleteOffers) (mem_range.mpr u.isLt) (mem_range.mpr v.isLt)
    (fun h=>huv (Fin.ext h))]
  let A := hostHits (degreePhysicalGraph N g) u (neighbors (degreePhysicalGraph N g) v)
  let B := commonNeighbors (range N) {u.val,v.val} (fun a b=>edge a b∈g)
  have he : A.image Fin.val=B := by
    ext y
    simp only [A,B,mem_image,hostHits,neighbors,mem_filter,mem_univ,true_and,commonNeighbors,
      mem_range,mem_insert,mem_singleton,forall_mem_insert,forall_eq,not_or]
    constructor
    · rintro ⟨a,⟨hv,hu⟩,rfl⟩
      exact ⟨a.isLt,⟨fun h=>hu.1 (Fin.ext h).symm,fun h=>hv.1 (Fin.ext h).symm⟩,
        by rintro b (rfl|rfl); exact List.mem_toFinset.mp hu.2; exact List.mem_toFinset.mp hv.2⟩
    · rintro ⟨h,_,hb⟩
      exact ⟨⟨y,h⟩,⟨(p3_physical_graph_edge_iff hCanon v ⟨y,h⟩).mpr
        (List.mem_toFinset.mpr (hb _ (Or.inr rfl))),
        (p3_physical_graph_edge_iff hCanon u ⟨y,h⟩).mpr
          (List.mem_toFinset.mpr (hb _ (Or.inl rfl)))⟩,rfl⟩
  change A.card=B.card
  rw [←he,card_image_of_injective A Fin.val_injective]

theorem p3_rank_fraction_actual_path_count {N : ℕ} {g G : Graph}
    (hSub : degreePhysicalGraph N G≤degreePhysicalGraph N g)
    (x z : Fin N) (hxz : x≠z)
    (hS : (p3PhysicalSeedPool N g x z).Nonempty) (B : ℕ)
    (hB : ∀ u v : Fin N,u≠v →
      (hostHits (degreePhysicalGraph N g) u (neighbors (degreePhysicalGraph N g) v)).card≤B) :
    let S := p3PhysicalSeedPool N g x z
    let f := terminalSeedDegreeFraction (uniformRootLaw S hS)
      (fun (_ : Unit)=>pathSeedSurvives (degreePhysicalGraph N G) x z) ()
    f*(S.card:ℝ) ≤ residualSimpleThreePaths (degreePhysicalGraph N G) x z ∧
      residualSimpleThreePaths (degreePhysicalGraph N G) x z ≤ f*(S.card:ℝ)+2*(B:ℝ)^2 := by
  dsimp only
  let S := p3PhysicalSeedPool N g x z
  let H := degreePhysicalGraph N G
  let F := residualSimpleThreeSeedRoster H x z
  let U := residualSimpleThreeSeedRoster (degreePhysicalGraph N g) x z
  let p := uniformRootLaw S hS
  let P := fun a : Fin N×Fin N=>H.Adj z a.1 ∧ H.Adj a.1 a.2 ∧ H.Adj a.2 x
  have hSU : S⊆U := filter_subset _ _
  have hF : U.filter P=F :=
    residual_simple_seed_roster_live (degreePhysicalGraph N g) H hSub x z
  have hEq : S.filter P=F∩S := by
    ext a
    rw [←hF,mem_inter,mem_filter,mem_filter]
    constructor
    · intro h
      exact ⟨⟨hSU h.1,h.2⟩,h.1⟩
    · exact fun h=>⟨h.2,h.1.2⟩
  have hm : 0<(S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  have hJ : terminalSeedDegreeFraction p (fun (_ : Unit)=>pathSeedSurvives H x z) ()*
      (S.card:ℝ)=((F∩S).card:ℝ) := by
    unfold terminalSeedDegreeFraction probability
    simp only [pathSeedSurvives,decide_eq_true_eq]
    change (∑ a,if P a then (if a∈S then 1/(S.card:ℝ) else 0) else 0)*(S.card:ℝ)=_
    have he (a : Fin N×Fin N) :
        (if P a then (if a∈S then 1/(S.card:ℝ) else 0) else 0)=
          (if a∈S.filter P then 1/(S.card:ℝ) else 0) := by
      by_cases h : P a <;> by_cases h' : a∈S <;> simp [h,h']
    simp_rw [he]
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,hEq]
    field_simp
  change terminalSeedDegreeFraction p (fun (_ : Unit)=>pathSeedSurvives H x z) ()*(S.card:ℝ)≤_ ∧ _
  rw [hJ,←residual_simple_seed_roster_card H x z hxz]
  have hFsub : F⊆U := by rw [←hF]; exact filter_subset _ _
  have hT : (F\S).card≤(U\S).card :=
    card_le_card (fun a ha=>mem_sdiff.mpr ⟨hFsub (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩)
  have hU := p3_physical_seed_pool_missing x z hxz B hB
  have hSD : (F\S).card+(F∩S).card=F.card := card_sdiff_add_card_inter _ _
  have hSD' : ((F\S).card:ℝ)+((F∩S).card:ℝ)=(F.card:ℝ) := by exact_mod_cast hSD
  have hMissing : ((F\S).card:ℝ)≤2*(B:ℝ)^2 := by exact_mod_cast hT.trans hU
  exact ⟨by exact_mod_cast card_le_card (inter_subset_left : F∩S⊆F),by linarith⟩

end
end JSP960.TerminalDegreeAdaptive.ManySpines


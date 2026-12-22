module

public import BookPrivateCavitySameMStaticTrueDegreeGateGateFirst
public import PriorityClockLaw
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal
noncomputable section

def degreeGatePositiveRankEvent (G : DegreeGateCoverChart) (S : Finset Offer) :
    Set ({t // t∈G.roster}→ℝ) :=
  JSP960.PriorityClockLaw.rankingEvent ((rankOutcomeLaw (Fintype.equivFin {t // t∈G.roster}).symm).outcomes.filter fun (ρ : Fin (Fintype.card {t // t∈G.roster}) ≃ {t // t∈G.roster})=>
    (0,1)∈degreeGateSetScan (fun _=>true) (List.ofFn fun i=>(ρ i).1) (degreeGateFiltered G.graph S).toFinset)

theorem degree_gate_positiveRank_event_measurable (G : DegreeGateCoverChart) (S : Finset Offer) :
    MeasurableSet (degreeGatePositiveRankEvent G S) :=
  MeasurableSet.iUnion (fun _=>JSP960.PriorityClockLaw.measurable_chamber _)

theorem degree_gate_clock_event_fixed_gate (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ)
    (τ : Offer) (S : Finset Offer) :
    let G := degreeGateLayers T (degreeGateCoverStart u v s0) d
    ∀ (_ : S⊆degreeGateSameType G τ) (z : {t // t∈G.roster}→ℝ),
      (∀ t,z t∈Set.Ioc 0 1) → Function.Injective z →
      ((fun t : {t // t∈G.roster}=>if t.1∈S then 0 else z t)∈degreeGateActualClockSurvival u v s0 T d ↔
        z∈degreeGatePositiveRankEvent G S) := by
  intro G hS z hWin hN
  obtain ⟨ρ,hρ⟩ := JSP960.PriorityClockLaw.exists_chamber hN
  let A := List.ofFn fun i=>(ρ i).1
  let c (t : Offer) := if ht : t∈G.roster then z ⟨t,ht⟩ else 0
  have hA : A.toFinset=G.roster := by
    ext t
    change (t∈(List.ofFn fun i=>(ρ i).1).toFinset) ↔ _
    simp only [List.mem_toFinset,List.mem_ofFn]
    constructor
    · rintro ⟨i,rfl⟩
      exact (ρ i).2
    · intro h
      exact ⟨ρ.symm ⟨t,h⟩,by simp⟩
  have hC (i : Fin (Fintype.card {t // t∈G.roster})) : c (ρ i).1=z (ρ i) := dite_eq_left (ρ i).2
  have hAN : A.Nodup := List.nodup_ofFn.mpr (fun i j h=>ρ.injective (Subtype.ext h))
  have hAS : A.Pairwise (fun t q=>c t≤c q) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    rw [hC,hC]
    exact (hρ hij).le
  have hAW (t : Offer) (ht : t∈A) : c t∈Set.Ioc 0 1 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    rw [hC]
    exact hWin _
  have hND (t : Offer) (ht : t∈A) (q : Offer) (hq : q∈A) (hne : q≠t) : c q≠c t := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
    rw [hC,hC]
    exact fun h=>hne (congrArg Subtype.val (hN h))
  have hEq := degree_gate_gatefirst_physical_scan u v s0 T d τ S A c hA hAN hAS hAW hND hS
  have hLeft : (fun t : {t // t∈G.roster}=>if t.1∈S then 0 else c t.1) =
      (fun t : {t // t∈G.roster}=>if t.1∈S then 0 else z t) := by
    funext t
    simp [c,t.2]
  rw [hLeft] at hEq
  rw [←hEq]
  constructor
  · intro hh
    exact Set.mem_iUnion.mpr ⟨⟨ρ,mem_filter.mpr ⟨by simp only [rankOutcomeLaw,mem_univ],hh⟩⟩,hρ⟩
  · intro hh
    obtain ⟨π',hπ'⟩ := Set.mem_iUnion.mp hh
    have hEq' := JSP960.PriorityClockLaw.chamber_unique hπ' hρ
    have hg := (mem_filter.mp π'.2).2
    rwa [hEq'] at hg
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

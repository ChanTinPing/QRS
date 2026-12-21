module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPhysicalPaySymm
public import BookPrivateCavitySameMStaticTrueDegreeGateHostVertexJumpBudget
public import TerminalDegreeLateEnergyWedgeCompare
public import TerminalDegreeLateEnergyCenter
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.TerminalDegreeAdaptive
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_late_actual_predictor_inventory (N : ℕ) (g : Graph) (base : Offer)
    (hG : ∀ e∈g,e.1<e.2 ∧ e.2<N)
    (hLive : (liveProposals (physicalCompleteOffers N) g).Nonempty) (v : Fin N) :
    lateDegreePredictor N g (lateDegreeRootPay N base g) v=
      ∑ e∈degreeGateVertexInventory g.toFinset v.val,
        degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) g := by
  let F (y : Fin N) := canonicalEdge v.val y.val
  let U := lateDegreeHostRow N g v
  let W := degreeGateVertexInventory g.toFinset v.val
  have hF : U.image F=W := by
    ext e
    constructor
    · rintro he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      have hY := (degree_physical_site_iff g v y).mp hy
      apply mem_filter.mpr
      refine ⟨hY.2,?_⟩
      change min v.val y.val=v.val ∨ max v.val y.val=v.val
      by_cases h : v.val≤y.val
      · exact Or.inl (min_eq_left h)
      · exact Or.inr (max_eq_left (le_of_not_ge h))
    · rintro h
      have hE := hG e (List.mem_toFinset.mp (mem_filter.mp h).1)
      rcases (mem_filter.mp h).2 with he|he
      · let y : Fin N:=⟨e.2,hE.2⟩
        have hy : v≠y := fun h=>hE.1.ne (he.trans (congrArg Fin.val h))
        have heq : F y=e := by
          apply Prod.ext
          · change min v.val e.2=e.1
            rw [←he,min_eq_left hE.1.le]
          · change max v.val e.2=e.2
            rw [←he,max_eq_right hE.1.le]
        have hMem : F y∈g.toFinset := heq.symm ▸ (mem_filter.mp h).1
        exact mem_image.mpr ⟨y,(degree_physical_site_iff g v y).mpr ⟨hy,hMem⟩,heq⟩
      · let y : Fin N:=⟨e.1,hE.1.trans hE.2⟩
        have hy : v≠y := fun h=>hE.1.ne ((congrArg Fin.val h).symm.trans he.symm)
        have heq : F y=e := by
          apply Prod.ext
          · change min v.val e.1=e.1
            rw [←he,min_eq_right hE.1.le]
          · change max v.val e.1=e.2
            rw [←he,max_eq_left hE.1.le]
        have hMem : F y∈g.toFinset := heq.symm ▸ (mem_filter.mp h).1
        exact mem_image.mpr ⟨y,(degree_physical_site_iff g v y).mpr ⟨hy,hMem⟩,heq⟩
  have hInj (y : Fin N) (_ : y∈U) (z : Fin N) (_ : z∈U) (h : F y=F z) : y=z := by
    have hMin := congrArg Prod.fst h
    have hMax := congrArg Prod.snd h
    change min v.val y.val=min v.val z.val at hMin
    change max v.val y.val=max v.val z.val at hMax
    apply Fin.ext
    have H₁ := min_add_max v.val y.val
    have H₂ := min_add_max v.val z.val
    omega
  unfold lateDegreePredictor
  rw [←show U.image F=degreeGateVertexInventory g.toFinset v.val by exact hF,sum_image hInj]
  apply sum_congr rfl
  intro y hy
  change degreeGatePhysicalRootPay clockMeasure v.val y.val base (physicalCompleteOffers N) g=
    degreeGatePhysicalRootPay clockMeasure (min v.val y.val) (max v.val y.val) base (physicalCompleteOffers N) g
  by_cases h : v.val≤y.val
  · rw [min_eq_left h,max_eq_right h]
  · have hh := le_of_not_ge h
    rw [min_eq_right hh,max_eq_left hh]
    exact degree_gate_actual_root_pay_swap clockMeasure (physicalCompleteOffers N) g base v.val y.val hLive

theorem degree_gate_vertex_energy_is_late_energy {V : Type*} [Fintype V] (f : V→ℝ) :
    degreeGateVectorSq (degreeGateVectorCenter f)=terminalVectorEnergy f := rfl

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

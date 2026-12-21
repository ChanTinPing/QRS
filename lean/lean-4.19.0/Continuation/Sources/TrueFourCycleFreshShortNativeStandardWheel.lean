module

public import TrueFourCycleFreshShortNativeStoppedRoster
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalDegreeAdaptive
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped BigOperators Classical
noncomputable section

abbrev OffFreshShortWheelCode (N r : ℕ) := Σ u : Fin N, WheelEmbedding N r u.val

def offFreshShortWheelLabels {N r : ℕ} (x : OffFreshShortWheelCode N r) :
    Fin N × (Fin (r+3)→Fin N) := (x.1,x.2.rim)

theorem off_fresh_short_wheel_labels_inj {N r : ℕ} :
    Function.Injective (offFreshShortWheelLabels (N:=N) (r:=r)) := by
  rintro ⟨u,W⟩ ⟨v,Z⟩ h
  have huv : u=v := congrArg Prod.fst h
  subst v
  have hp : W.rim=Z.rim := by
    apply Function.Embedding.ext
    intro i
    exact congrFun (congrArg Prod.snd h) i
  cases W
  cases Z
  cases hp
  rfl

theorem off_fresh_short_standard_wheel_valid {N r : ℕ} (x : OffFreshShortWheelCode N r) :
    bflMomentSeedValid (Finset.range N) (wheelRequired x.2) := by
  rcases x with ⟨u,W⟩
  intro e he
  rw [wheelRequired,Finset.mem_union,wheelSpokes,wheelRim] at he
  have aux (a b : ℕ) (ha : a<N) (hb : b<N) (hne : a≠b) :
      (edge a b).1<(edge a b).2 ∧ (edge a b).1∈Finset.range N ∧
        (edge a b).2∈Finset.range N := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [edge_of_le h.le]
      exact ⟨h,Finset.mem_range.mpr ha,Finset.mem_range.mpr hb⟩
    · rw [edge_comm a b,edge_of_le h.le]
      exact ⟨h,Finset.mem_range.mpr hb,Finset.mem_range.mpr ha⟩
  rcases he with he|he
  · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp he
    exact aux u.val (W.rim j).val u.isLt (W.rim j).isLt (Ne.symm (W.noHub j))
  · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp he
    exact aux (W.rim j).val (W.rim (rimNext j)).val (W.rim j).isLt (W.rim _).isLt
      (fun h=>rimNext_ne j ((W.rim.injective (Fin.ext h)).symm))

theorem off_fresh_short_native_standard_wheel_roster (N i M r : ℕ)
    (hN : 12≤N) (hi : i≤actualCut offDeepEta N) (hM : 2*(r+3)≤M) :
    let m₀ := lowerCommonM₀ N
    let m := m₀-3*(i:ℝ)
    let p := m/m₀
    let δ := (N:ℝ)^(-offDeepA)
    let K := (N:ℝ)/m₀^2
    let ε := 2*δ*(Real.log m₀-Real.log m)+(M:ℝ)/(K*m^2)+3/m
    guardedHostMean (physicalCompleteOffers N) (offDeepWheelGood N)
      (fun G=>∑ x : OffFreshShortWheelCode N r, hostSeedIndicator (wheelRequired x.2) G)
      i 0 (physicalCompleteGraph N) ≤
      Real.exp ((M:ℝ)*ε)*(N:ℝ)*((N:ℝ)*p^2)^(r+3) :=
  off_fresh_short_native_stopped_wheel_roster Finset.univ N i M (r+3) hN hi
    (fun x : OffFreshShortWheelCode N r=>wheelRequired x.2) hM
    (fun x _=>off_fresh_short_standard_wheel_valid x) (fun x _=>wheelRequired_card x.2)
    offFreshShortWheelLabels (fun _ _ _ _ h=>off_fresh_short_wheel_labels_inj h)

end
end JSP960.TrueFourCycle

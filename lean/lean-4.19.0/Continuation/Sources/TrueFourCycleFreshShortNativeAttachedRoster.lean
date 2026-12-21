module

public import TrueFourCycleFreshShortNativeAttachedLabels
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalDegreeAdaptive
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped BigOperators Classical
noncomputable section

def offFreshShortAttachedSeed {N r : ℕ} (j : Fin (r+3)) (x : OffFreshShortAttachedCode N r) :
    Finset Edge :=
  insert (edge x.1.1.val x.2.val)
    (insert (edge (x.1.2.rim j).val x.2.val) (wheelRequired x.1.2))

def offFreshShortAttachedGood {N r : ℕ} (x : OffFreshShortAttachedCode N r) : Prop :=
  x.2.val≠x.1.1.val ∧ ∀ i, (x.1.2.rim i).val≠x.2.val

theorem off_fresh_short_attached_seed_card {N r : ℕ} (j : Fin (r+3))
    (x : OffFreshShortAttachedCode N r) (hx : offFreshShortAttachedGood x) :
    (offFreshShortAttachedSeed j x).card=2*(r+4) := by
  let S := offFreshShortAttachedSeed j x
  have hG : S.toList.toFinset=S := Finset.toList_toFinset _
  have hW : wheelRequired x.1.2⊆S.toList.toFinset := by
    rw [hG]
    intro e he
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)
  have h₁ : edge x.1.1.val x.2.val∈S.toList.toFinset := by
    rw [hG]; exact Finset.mem_insert_self _ _
  have h₂ : edge (x.1.2.rim j).val x.2.val∈S.toList.toFinset := by
    rw [hG]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  exact (off_fresh_short_wheel_add_parent S.toList x.1.2 x.2.val j hx.1 hx.2 hW h₁ h₂).2

theorem off_fresh_short_attached_seed_valid {N r : ℕ} (j : Fin (r+3))
    (x : OffFreshShortAttachedCode N r) (hx : offFreshShortAttachedGood x) :
    bflMomentSeedValid (Finset.range N) (offFreshShortAttachedSeed j x) := by
  have hex (a b : Fin N) (hne : a.val≠b.val) :
      (edge a.val b.val).1<(edge a.val b.val).2 ∧
      (edge a.val b.val).1∈Finset.range N ∧ (edge a.val b.val).2∈Finset.range N := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [edge_of_le h.le]
      exact ⟨h,Finset.mem_range.mpr a.isLt,Finset.mem_range.mpr b.isLt⟩
    · rw [edge_comm a.val b.val,edge_of_le h.le]
      exact ⟨h,Finset.mem_range.mpr b.isLt,Finset.mem_range.mpr a.isLt⟩
  intro e he
  simp only [offFreshShortAttachedSeed,Finset.mem_insert] at he
  rcases he with rfl|rfl|he
  · exact hex _ _ (Ne.symm hx.1)
  · exact hex _ _ (hx.2 j)
  · exact off_fresh_short_standard_wheel_valid x.1 e he

theorem off_fresh_short_native_attached_wheel_roster (N i M r : ℕ) (j : Fin (r+3))
    (hN : 12≤N) (hi : i≤actualCut offDeepEta N) (hM : 2*(r+4)≤M) :
    let m₀ := lowerCommonM₀ N
    let m := m₀-3*(i:ℝ)
    let p := m/m₀
    let δ := (N:ℝ)^(-offDeepA)
    let K := (N:ℝ)/m₀^2
    let ε := 2*δ*(Real.log m₀-Real.log m)+(M:ℝ)/(K*m^2)+3/m
    guardedHostMean (physicalCompleteOffers N) (offDeepWheelGood N)
      (fun G=>∑ x∈Finset.univ.filter (offFreshShortAttachedGood (N:=N) (r:=r)),
        hostSeedIndicator (offFreshShortAttachedSeed j x) G)
      i 0 (physicalCompleteGraph N) ≤
      Real.exp ((M:ℝ)*ε)*(N:ℝ)*((N:ℝ)*p^2)^(r+4) :=
  off_fresh_short_native_stopped_wheel_roster (Finset.univ.filter (offFreshShortAttachedGood (N:=N) (r:=r)))
    N i M (r+4) hN hi (offFreshShortAttachedSeed j) hM
    (fun x hx=>off_fresh_short_attached_seed_valid j x (Finset.mem_filter.mp hx).2)
    (fun x hx=>off_fresh_short_attached_seed_card j x (Finset.mem_filter.mp hx).2)
    offFreshShortAttachedLabels (fun _ _ _ _ heq=>off_fresh_short_attached_labels_inj heq)

end
end JSP960.TrueFourCycle

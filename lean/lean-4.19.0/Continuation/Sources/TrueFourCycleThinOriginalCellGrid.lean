module

public import TrueFourCycleThinOriginalBankScore
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offThinOriginalCell (N d u k a : ℕ) (G : Graph)
    (P : DegreeGateHostMarkedObject→Prop) : Finset DegreeGateHostMarkedObject :=
  ((degreeGateNativeMarkedSector N d (k+a) (k+(u-k-a)) k G) ∩
    offThinOriginalBank N d G).filter P

/-- The positive union count, common count and left exclusive length
identify one layout of each admitted mark. This reads the actual
common count at zero without dropping a first shared birth. -/
theorem off_thin_original_cell_mem
    (N d u k a : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (hk : k≤u) (ha : a≤u-k) (P : DegreeGateHostMarkedObject→Prop)
    (z : DegreeGateHostMarkedObject) :
    z∈offThinOriginalCell N d u k a G P ↔
      z∈offThinOriginalBank N d G ∧ P z ∧
        (degreeGateNativePositiveCount N d G z,longInjectiveCommonCount z,
          z.2.1.1.length-longInjectiveCommonCount z)=(u,k,a) := by
  constructor
  · intro hz
    obtain ⟨⟨hN,hB⟩,hP⟩ := (mem_filter.mp hz).imp (fun h=>mem_inter.mp h) id
    have hU := off_thin_native_cell_positive_count _ _ _ _ _ _ _ hN
    obtain ⟨_,_,hL,_,hK⟩ := longInjective_native_sector_unpack _ _ _ _ _ _ _ hN
    have hK' : longInjectiveCommonCount z=k := longInjective_common_count_unique _ _ hK
    refine ⟨hB,hP,?_⟩
    simp only [Prod.mk.injEq]
    exact ⟨by omega,hK',by omega⟩
  · rintro ⟨hB,hP,hC⟩
    have hU : degreeGateNativePositiveCount N d G z=u := congrArg Prod.fst hC
    have hK := congrArg (fun x : ℕ×ℕ×ℕ=>x.2.1) hC
    have hA := congrArg (fun x : ℕ×ℕ×ℕ=>x.2.2) hC
    let l := z.2.1.1.length
    let r := z.2.1.2.length
    let s := longInjectiveCommonCount z
    change s=k at hK
    change l-s=a at hA
    have hN := off_thin_original_bank_native N d G hG z hB
    have hSize := off_thin_native_cell_positive_count N d l r s G z hN
    have hShared := longInjective_common_count_spec z.2.1.1 z.2.1.2
    change s≤l ∧ s≤r ∧ _ at hShared
    have hl : l=k+a := by omega
    have hr : r=k+(u-k-a) := by omega
    change z∈degreeGateNativeMarkedSector N d l r s G at hN
    rw [hl,hr,hK] at hN
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hN,hB⟩,hP⟩

theorem off_thin_original_cell_grid_sum
    {M : Type*} [AddCommMonoid M]
    (N d J lo : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (P : DegreeGateHostMarkedObject→Prop) (f : DegreeGateHostMarkedObject→M) :
    (∑ z∈(offThinOriginalBank N d G).filter (fun z=>P z ∧
      lo≤degreeGateNativePositiveCount N d G z ∧ degreeGateNativePositiveCount N d G z≤J),f z)=
      ∑ u∈Icc lo J,∑ k∈range (u+1),∑ a∈range (u-k+1),
        ∑ z∈offThinOriginalCell N d u k a G P,f z := by
  let A := (offThinOriginalBank N d G).filter (fun z=>P z ∧
    lo≤degreeGateNativePositiveCount N d G z ∧ degreeGateNativePositiveCount N d G z≤J)
  let U (z : DegreeGateHostMarkedObject) := degreeGateNativePositiveCount N d G z
  let K (z : DegreeGateHostMarkedObject) := longInjectiveCommonCount z
  let B (z : DegreeGateHostMarkedObject) := z.2.1.1.length-K z
  have hU : ∀ z∈A,U z∈Icc lo J := fun z hz=>mem_Icc.mpr (mem_filter.mp hz).2.2
  have hArms (z : DegreeGateHostMarkedObject) (hz : z∈A) :
      K z≤U z ∧ B z≤U z-K z := by
    have hN := off_thin_original_bank_native N d G hG z (mem_filter.mp hz).1
    have hN' := off_thin_native_cell_positive_count _ _ _ _ _ _ _ hN
    have hR := longInjective_common_count_spec z.2.1.1 z.2.1.2
    change K z≤z.2.1.1.length ∧ K z≤z.2.1.2.length ∧ _ at hR
    change U z=z.2.1.1.length+(z.2.1.2.length-K z) at hN'
    unfold B
    omega
  change (∑ z∈A,f z)=_
  rw [←Finset.sum_fiberwise_of_maps_to (g:=U) hU]
  apply sum_congr rfl
  intro u hu
  have hK : ∀ z∈A.filter (fun z=>U z=u),K z∈range (u+1) := by
    intro z hz
    obtain ⟨hZ,hUz⟩ := mem_filter.mp hz
    exact mem_range.mpr (Nat.lt_succ_of_le ((hArms z hZ).1.trans_eq hUz))
  rw [←Finset.sum_fiberwise_of_maps_to (g:=K) hK]
  apply sum_congr rfl
  intro k hk
  have hB : ∀ z∈(A.filter (fun z=>U z=u)).filter (fun z=>K z=k),B z∈range (u-k+1) := by
    intro z hz
    obtain ⟨⟨hZ,hUz⟩,hKz⟩ := (mem_filter.mp hz).imp (fun H=>mem_filter.mp H) id
    apply mem_range.mpr
    have H := (hArms z hZ).2
    omega
  rw [←Finset.sum_fiberwise_of_maps_to (g:=B) hB]
  apply sum_congr rfl
  intro a ha
  apply sum_congr _ (fun _ _=>rfl)
  ext z
  rw [off_thin_original_cell_mem N d u k a G hG
    (Nat.le_of_lt_succ (mem_range.mp hk)) (Nat.le_of_lt_succ (mem_range.mp ha)) P]
  simp only [A,mem_filter,Prod.mk.injEq]
  change (((z∈offThinOriginalBank N d G ∧ P z ∧ lo≤U z ∧ U z≤J) ∧ U z=u) ∧
    K z=k) ∧ B z=a ↔ z∈offThinOriginalBank N d G ∧ P z ∧ U z=u ∧ K z=k ∧ B z=a
  have hRange : U z=u → lo≤U z ∧ U z≤J := fun h=>h.symm ▸ mem_Icc.mp hu
  constructor
  · rintro ⟨⟨⟨⟨hZ,hP,_⟩,hU⟩,hK⟩,hB⟩
    exact ⟨hZ,hP,hU,hK,hB⟩
  · rintro ⟨hZ,hP,hU,hK,hB⟩
    exact ⟨⟨⟨⟨hZ,hP,hRange hU⟩,hU⟩,hK⟩,hB⟩

theorem off_thin_original_cell_grid_dial
    (N d J lo : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (P : DegreeGateHostMarkedObject→Prop) (K : Edge→ℝ) (b : ℝ) :
    offNativeRetainedDialScore N d G ((offThinOriginalBank N d G).filter
      (fun z=>P z ∧ lo≤degreeGateNativePositiveCount N d G z ∧ degreeGateNativePositiveCount N d G z≤J)) K b=
      ∑ u∈Icc lo J,∑ k∈range (u+1),∑ a∈range (u-k+1),
        offNativeRetainedDialScore N d G (offThinOriginalCell N d u k a G P) K b := by
  unfold offNativeRetainedDialScore
  rw [off_thin_original_cell_grid_sum N d J lo G hG P]
  simp only [mul_sum,sum_div]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

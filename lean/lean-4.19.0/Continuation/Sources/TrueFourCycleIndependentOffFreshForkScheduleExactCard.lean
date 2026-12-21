module

public import BookPrivateCavitySameMStaticTrueDegreeGateForkSchedules
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.PriorityClockLaw
open scoped Classical
noncomputable section

set_option maxHeartbeats 800000 in
/-- Every l-subset of the first l+r sorted coordinates canonically
selects the left arm. The right arm gets the complement in increasing
order and the common trunk gets the last k coordinates. -/
theorem off_fresh_fork_schedule_exact_card (k l r : ℕ) :
    (degreeGateForkSchedules k l r).card=(l+r).choose l := by
  apply le_antisymm (degree_gate_fork_schedule_card k l r)
  let U : Finset (Fin (l+r)) := Finset.univ
  have hlower : (U.powersetCard l).card≤(degreeGateForkSchedules k l r).card := by
    let A := {S : Finset (Fin (l+r)) // S∈U.powersetCard l}
    let L (s : A) : Fin l ≃o ↥s.1 := s.1.orderIsoOfFin (Finset.mem_powersetCard.mp s.2).2
    have hRcard (s : A) : (s.1ᶜ).card=r := by
      rw [Finset.card_compl,(Finset.mem_powersetCard.mp s.2).2,Fintype.card_fin]
      omega
    let R (s : A) : Fin r ≃o ↥(s.1ᶜ) := (s.1ᶜ).orderIsoOfFin (hRcard s)
    let low (s : A) : Fin l ⊕ Fin r → Fin (l+r) :=
      Sum.elim (fun i=>(L s i).1) (fun i=>(R s i).1)
    have hLow (s : A) : Function.Bijective (low s) := by
      constructor
      · rintro (i|i) (j|j) he
        · exact congrArg Sum.inl ((L s).injective (Subtype.ext he))
        · change (L s i).1 = (R s j).1 at he
          exact False.elim ((mem_compl.mp (R s j).2) (he ▸ (L s i).2))
        · change (R s i).1 = (L s j).1 at he
          exact False.elim ((mem_compl.mp (R s i).2) (he.symm ▸ (L s j).2))
        · exact congrArg Sum.inr ((R s).injective (Subtype.ext he))
      · intro i
        by_cases hi : i∈s.1
        · obtain ⟨j,hj⟩ := (L s).surjective ⟨i,hi⟩
          exact ⟨Sum.inl j,congrArg Subtype.val hj⟩
        · obtain ⟨j,hj⟩ := (R s).surjective ⟨i,mem_compl.mpr hi⟩
          exact ⟨Sum.inr j,congrArg Subtype.val hj⟩
    let f (s : A) : DegreeGateForkSlots k l r → Fin (l+r+k) :=
      Sum.elim (fun i=>Fin.castAdd k (low s i)) (fun i=>Fin.natAdd (l+r) i)
    have hf (s : A) : Function.Bijective (f s) := by
      constructor
      · rintro (i|i) (j|j) he
        · have hv := congrArg Fin.val he
          exact congrArg Sum.inl ((hLow s).1 (Fin.ext hv))
        · have hh := congrArg Fin.val he
          have hi := (low s i).2
          simp [f] at hh
          omega
        · have hh := congrArg Fin.val he
          have hj := (low s j).2
          simp [f] at hh
          omega
        · apply congrArg Sum.inr
          apply Fin.ext
          have hh := congrArg Fin.val he
          simpa [f] using hh
      · intro j
        by_cases hj : j.1<l+r
        · obtain ⟨i,hi⟩ := (hLow s).2 ⟨j.1,hj⟩
          refine ⟨Sum.inl i,Fin.ext ?_⟩
          have hv := congrArg Fin.val hi
          exact hv
        · refine ⟨Sum.inr ⟨j.1-(l+r),by have h := j.2; omega⟩,Fin.ext ?_⟩
          show l+r+(j.1-(l+r))=j.1
          omega
    let E (s : A) := (Equiv.ofBijective (f s) (hf s)).symm
    have hE (s : A) : E s∈degreeGateForkSchedules k l r := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_,?_,?_,?_⟩
      · intro i j hij
        change ((L s i).1).1<((L s j).1).1
        exact (L s).strictMono hij
      · intro i j hij
        change ((R s i).1).1<((R s j).1).1
        exact (R s).strictMono hij
      · intro i j hij
        change l+r+i.1<l+r+j.1
        omega
      · intro i j
        change (low s i).1<l+r+j.1
        have hi := (low s i).2
        omega
    have hInj : Function.Injective E := by
      intro s s' h
      apply Subtype.ext
      ext i
      constructor
      · intro hi
        obtain ⟨j,hj⟩ := (L s).surjective ⟨i,hi⟩
        have he := congrArg (fun w=>w.symm (.inl (.inl j))) h
        have hVal := congrArg Fin.val he
        have hV : (L s j).1=(L s' j).1 := Fin.ext hVal
        have hv : (L s j).1 = i := congrArg Subtype.val hj
        rw [←hv,hV]
        exact (L s' j).2
      · intro hi
        obtain ⟨j,hj⟩ := (L s').surjective ⟨i,hi⟩
        have he := congrArg (fun w=>w.symm (.inl (.inl j))) h.symm
        have hVal := congrArg Fin.val he
        have hV : (L s' j).1=(L s j).1 := Fin.ext hVal
        have hv : (L s' j).1 = i := congrArg Subtype.val hj
        rw [←hv,hV]
        exact (L s j).2
    have hCard := Fintype.card_le_of_injective
      (fun s : A => (⟨E s,hE s⟩ : ↥(degreeGateForkSchedules k l r)))
      (fun _ _ h=>hInj (congrArg Subtype.val h))
    simpa only [A,Fintype.card_coe] using hCard
  simpa only [U,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] using hlower

#print axioms off_fresh_fork_schedule_exact_card
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

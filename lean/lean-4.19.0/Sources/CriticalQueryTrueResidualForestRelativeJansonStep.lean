module

public import CriticalQueryReferenceVetoDependency
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
open scoped Classical
noncomputable section
variable {Ω I : Type*} [Fintype Ω] [DecidableEq I]

theorem forest_janson_relative_insert (P : FiniteLaw Ω) (A : I→Ω→Prop)
    (S D : Finset I) (i : I)
    (hInd : eventProb P (fun x=>A i x∧avoids A (S\D) x) =
      eventProb P (A i)*eventProb P (avoids A (S\D)))
    (hAnti : ∀ j∈D,eventProb P (fun x=>(A i x∧A j x)∧avoids A (S\D) x) ≤
      eventProb P (fun x=>A i x∧A j x)*eventProb P (avoids A (S\D))) :
    eventProb P (avoids A (insert i S))≤
      ((1-eventProb P (A i))+(∑ j∈D,eventProb P (fun x=>A i x∧A j x)))*
        eventProb P (avoids A S) := by
  classical
  let B := avoids A S
  let C := avoids A (S\D)
  let p := eventProb P (A i)
  let J := ∑ j∈D,eventProb P (fun x=>A i x∧A j x)
  have hBC : ∀ x,B x→C x := fun x h j hj=>h j (mem_sdiff.mp hj).1
  have hC (x : Ω) (hx : C x) (h : ¬B x) : ∃ j∈D,A j x := by
    by_contra! hn
    apply h
    intro j hj
    by_cases hD : j∈D
    · exact hn j hD
    · exact hx j (mem_sdiff.mpr ⟨hj,hD⟩)
  have hW : eventProb P (fun x=>(A i x∧C x)∧¬B x)≤J*eventProb P C := by
    calc
      _ ≤ eventProb P (fun x=> ∃ j∈D,(A i x∧A j x)∧C x) := by
        apply eventProb_mono
        intro x hx
        obtain ⟨j,hj,hA⟩ := hC x hx.1.2 hx.2
        exact ⟨j,hj,⟨hx.1.1,hA⟩,hx.1.2⟩
      _ ≤ ∑ j∈D,eventProb P (fun x=>(A i x∧A j x)∧C x) := eventProb_union_le _ _ _
      _ ≤ _ := by
        unfold J
        rw [Finset.sum_mul]
        exact sum_le_sum hAnti
  have hLo : (p-J)*eventProb P B ≤ eventProb P (fun x=> A i x∧B x) := by
    by_cases hPJ : 0≤p-J
    · have HH := eventProb_split P (fun x=>A i x∧C x) B
      have hB : (fun x=>(A i x∧C x)∧B x)=(fun x=>A i x∧B x) := by
        funext x
        exact propext ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hBC x h.2⟩,h.2⟩⟩
      rw [hB] at HH
      change eventProb P (fun x=>A i x∧C x)=p*eventProb P C at hInd
      rw [hInd] at HH
      refine (mul_le_mul_of_nonneg_left (eventProb_mono P B C hBC) hPJ).trans ?_
      nlinarith only [HH,hW]
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hPJ) (eventProb_nonneg P B)).trans
        (eventProb_nonneg P _)
  rw [eventProb_avoids_insert]
  change eventProb P B-eventProb P (fun x=>A i x∧B x)≤(1-p+J)*eventProb P B
  nlinarith only [hLo]

#print axioms forest_janson_relative_insert
end
end JSP960.CriticalQuery.FixedSample

module

public import TrueFourCycleIndependentOffNativeExposureSector
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical
noncomputable section

/-- A reduced actual read has no repeats; adding back its second marked
alias restores exactly one repeat, independently of the split lengths. -/
theorem off_reduced_native_exposure_exactly_one {A B : Type*}
    (φ : A → B) (F : List A) (c : A) (U : Finset A)
    (hU : U=(F++[c]).toFinset)
    (hFormal : (F++[c]).Nodup) (hReduced : (F.map φ).Nodup)
    (hMeeting : φ c∈F.map φ) :
    U.card-(U.image φ).card=1 := by
  have hC : U.card=F.length+1 := by
    rw [hU,List.toFinset_card_of_nodup hFormal,List.length_append]
    rfl
  have hPaint : U.image φ=(F.map φ).toFinset := by
    rw [hU]
    ext y
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_append,List.mem_singleton,List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rcases hx with hx|rfl
      · exact ⟨x,hx,rfl⟩
      · exact List.mem_map.mp hMeeting
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,Or.inl hx,rfl⟩
  rw [hC,hPaint,List.toFinset_card_of_nodup hReduced,List.length_map]
  omega

end
end JSP960.TrueFourCycle

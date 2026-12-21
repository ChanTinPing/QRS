module

public import TrueFourCycleThinNativeOwnerClosure
public import TrueFourCycleThinFreshShortSectorPath
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem off_thin_fresh_return_schedule_of_long (r : ℕ) (base : Offer)
    (hLong : ∃ L₀ : ℕ,∀ L≥L₀,∃ D : ℕ→ℕ→ℕ,∀ depth : ℕ→ℕ→ℕ,
      (∀ N i,D N i≤depth N i)→OffThinRetainedSectorPathSmall r L base depth .returnLong) :
    OffThinFreshReturnSchedule r base := by
  obtain ⟨L₀,hL⟩ := hLong
  refine ⟨L₀,?_⟩
  intro L hL₀
  obtain ⟨A,hA⟩ := off_thin_actual_fresh_short_sector_path r L base
  obtain ⟨B,hB⟩ := hL L hL₀
  refine ⟨fun N i=>max (A N i) (B N i),?_⟩
  intro depth hd
  exact ⟨hA depth (fun N i=>(le_max_left _ _).trans (hd N i)),
    hB depth (fun N i=>(le_max_right _ _).trans (hd N i))⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

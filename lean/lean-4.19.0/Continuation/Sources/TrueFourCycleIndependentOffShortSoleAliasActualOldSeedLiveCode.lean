module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldWheelLabelRange
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- The seed admission is now entirely physical: live spokes
supply the Fin N labels and the same seed supplies the bank entry.
No separate label-range hypothesis is imposed. -/
theorem off_short_old_fixed_distinct_seed_live_code
    (N u : ℕ) (G : Graph) (x a b : ℕ) (R : List ℕ)
    (hG : G.Sublist (physicalCompleteGraph N))
    (hLen : (a::R++[b]).length=u) (hR : 0<R.length)
    (hRim : (a::R++[b]).Nodup) (hX : x∉a::R++[b])
    (hHost : offShortAliasWheelSeed x a b R⊆G.toFinset) :
    ∃ q∈offShortAliasFixedLiveWheelBank N u false,
      List.ofFn (fun i=>(q i).val)=x::a::R++[b] ∧
      offShortAliasFixedSeed N u false q⊆G.toFinset := by
  have hSpokes : ∀ j∈a::R++[b],edge x j∈G.toFinset := by
    intro j hj
    apply hHost
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hj))
  have hInside := off_short_old_actual_wheel_line_in_range N G hG x a (R++[b]) hSpokes
  obtain ⟨q,hQ,hLive,hCard,_⟩ := off_short_alias_encode_distinct_host_seed N u G x a b R
    hG hLen hInside hR hRim hX hHost
  exact ⟨q,off_short_alias_fixed_live_wheel_bank_member N u G false q hG hLive hCard,hQ,hLive⟩

theorem off_short_old_fixed_shared_seed_live_code
    (N u : ℕ) (G : Graph) (x a b z : ℕ) (R : List ℕ)
    (hG : G.Sublist (physicalCompleteGraph N))
    (hLen : (a::R++[b]).length+1=u) (hR : 0<R.length)
    (hRim : (a::R++[b]).Nodup) (hX : x∉a::R++[b])
    (hZ : z∉a::R++[b]) (hzx : z≠x)
    (hHost : offShortAliasExtendedWheelSeed x a b z R⊆G.toFinset) :
    ∃ q∈offShortAliasFixedLiveWheelBank N u true,
      List.ofFn (fun i=>(q i).val)=x::z::a::R++[b] ∧
      offShortAliasFixedSeed N u true q⊆G.toFinset := by
  have hz : edge x z∈G.toFinset := hHost (Finset.mem_insert_self _ _)
  have hSpokes : ∀ j∈a::R++[b],edge x j∈G.toFinset := by
    intro j hj
    apply hHost
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hj))))
  have hInside := off_short_old_actual_extended_line_in_range N G hG x z a (R++[b]) hz hSpokes
  obtain ⟨q,hQ,hLive,hCard,_⟩ := off_short_alias_encode_shared_host_seed N u G x z a b R
    hG hLen hInside hR hRim hX hZ hzx hHost
  exact ⟨q,off_short_alias_fixed_live_wheel_bank_member N u G true q hG hLive hCard,hQ,hLive⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

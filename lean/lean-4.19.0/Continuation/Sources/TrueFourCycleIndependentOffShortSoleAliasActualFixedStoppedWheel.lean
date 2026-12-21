module

public import TrueFourCycleIndependentOffShortSoleAliasActualFixedHostCodes
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The fixed stopped bank is independent of which prefix host is
sampled. An actual code is admitted by its already proved size and
true physical labels. -/
def offShortAliasFixedLiveWheelBank (N u : ℕ) (shared : Bool) :
    Finset (Fin (u+1)→Fin N) :=
  univ.filter (fun q=>(offShortAliasFixedSeed N u shared q).card=2*u ∧
    bflMomentSeedValid (range N) (offShortAliasFixedSeed N u shared q))

theorem off_short_alias_fixed_live_wheel_bank_member (N u : ℕ) (G : Graph)
    (shared : Bool) (q : Fin (u+1)→Fin N)
    (hG : G.Sublist (physicalCompleteGraph N))
    (hHost : offShortAliasFixedSeed N u shared q⊆G.toFinset)
    (hCard : (offShortAliasFixedSeed N u shared q).card=2*u) :
    q∈offShortAliasFixedLiveWheelBank N u shared := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hCard,
    off_short_alias_live_seed_valid N G _ hG hHost⟩

theorem off_short_alias_true_stopped_fixed_wheel_count
    (N i u : ℕ) (shared : Bool) (good : ℕ→Graph→Prop) (δ K : ℝ)
    (hδ : 0≤δ) (hK : 0<K)
    (hm : 0<lowerCommonM₀ N-3*(i:ℝ))
    (hG : ∀ j G,good j G→G.Nodup ∧
       (G.toFinset.card:ℝ)=lowerCommonM₀ N-3*(j:ℝ) ∧ G.toFinset.Nonempty ∧
       (∀ e∈G,e.1<e.2) ∧ (∀ e∈G,
         (1-δ)*(K*(lowerCommonM₀ N-3*(j:ℝ))^2)≤
           ((trackingWedges (physicalCompleteOffers N) G e).card:ℝ) ∧
         ((trackingWedges (physicalCompleteOffers N) G e).card:ℝ)≤
           (1+δ)*(K*(lowerCommonM₀ N-3*(j:ℝ))^2))) :
    let m₀ := lowerCommonM₀ N
    let m := m₀-3*(i:ℝ)
    let p := m/m₀
    let h := (N:ℝ)*p^2
    let e := 2*δ*(Real.log m₀-Real.log m)+(2*u:ℕ)/(K*m^2)+3/m
    guardedHostMean (physicalCompleteOffers N) good
      (fun G=>∑ q∈offShortAliasFixedLiveWheelBank N u shared,
        hostSeedIndicator (offShortAliasFixedSeed N u shared q) G)
       i 0 (physicalCompleteGraph N) ≤
      Real.exp ((2*u:ℕ)*e)*((N:ℝ)*h^u) :=
  off_short_alias_true_stopped_fixed_array_bank N i u (offShortAliasFixedLiveWheelBank N u shared)
    (offShortAliasFixedSeed N u shared) good δ K hδ hK hm hG
    (fun _q hq=>(Finset.mem_filter.mp hq).2)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

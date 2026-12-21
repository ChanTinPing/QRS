module

public import TrueFourCycleFreshShortNativeStoppedGuard
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalDegreeAdaptive
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped BigOperators Classical
noncomputable section

theorem off_fresh_short_native_stopped_wheel_roster {X : Type*} (A : Finset X)
    (N i M k : ℕ) (hN : 12≤N) (hi : i≤actualCut offDeepEta N)
    (S : X→Finset Edge) (hM : 2*k≤M)
    (hValid : ∀ x∈A,bflMomentSeedValid (Finset.range N) (S x))
    (hSize : ∀ x∈A,(S x).card=2*k)
    (hLabels : X→Fin N × (Fin k→Fin N))
    (hInj : Set.InjOn hLabels (↑A : Set X)) :
    let m₀ := lowerCommonM₀ N
    let m := m₀-3*(i:ℝ)
    let p := m/m₀
    let δ := (N:ℝ)^(-offDeepA)
    let K := (N:ℝ)/m₀^2
    let ε := 2*δ*(Real.log m₀-Real.log m)+(M:ℝ)/(K*m^2)+3/m
    guardedHostMean (physicalCompleteOffers N) (offDeepWheelGood N)
      (fun G=>∑ x∈A, hostSeedIndicator (S x) G) i 0 (physicalCompleteGraph N) ≤
      Real.exp ((M:ℝ)*ε)*(N:ℝ)*((N:ℝ)*p^2)^k := by
  intro m₀ m p δ K ε
  have hcard : (A.card:ℝ) ≤ (N:ℝ)^(k+1) := by
    have hc : A.card≤Fintype.card (Fin N × (Fin k→Fin N)) := by
      simpa using Finset.card_le_card_of_injOn (t:=Finset.univ) hLabels
        (fun _ _=>Finset.mem_univ _) (fun a ha b hb h=>hInj ha hb h)
    have hNcard : A.card≤N^(k+1) := by
      simpa [Fintype.card_prod,Fintype.card_fun,pow_succ, Nat.mul_comm] using hc
    exact_mod_cast hNcard
  have hPN : 0≤p := by
    obtain ⟨hE,_,_⟩ := integer_cut_log_and_edges (eta:=offDeepEta)
      (by norm_num [offDeepEta]) (by norm_num [offDeepEta]) hN
    have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hh : 0<lowerCommonM₀ N-3*(actualCut offDeepEta N:ℝ) :=
      (Real.rpow_pos_of_pos hN0 _).trans_le (by
        simpa only [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose] using hE)
    have hiR : (i:ℝ)≤(actualCut offDeepEta N:ℝ) := by exact_mod_cast hi
    apply div_nonneg
    · dsimp [m,m₀]
      linarith only [hh,hiR]
    · dsimp [m₀]
      linarith only [hh,Nat.cast_nonneg (α:=ℝ) (actualCut offDeepEta N)]
  rw [guardedHostMean_finite_sum]
  simp_rw [guardedHostMean_seed]
  have hB := off_fresh_short_wheel_roster_payment A
    (fun x=>guardedSeedSurvival (physicalCompleteOffers N) (S x) (offDeepWheelGood N)
      i 0 (physicalCompleteGraph N)) (N:ℝ) p (Real.exp ((M:ℝ)*ε)) k
    hPN (Real.exp_pos _).le hcard
    (fun x hx=>off_fresh_short_native_stopped_wheel_seed N i M k hN hi (S x)
      (hValid x hx) (hSize x hx) hM)
  exact hB

end
end JSP960.TrueFourCycle

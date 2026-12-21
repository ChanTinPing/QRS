module

public import BookPrivateCavitySameMStaticPositiveT4NativePatternLower
public import TerminalDegreeLateEnergyPortableT4NativeQuery
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Finset Filter Reservoir
open scoped BigOperators Topology Classical
noncomputable section


set_option maxHeartbeats 2200000
theorem t4_actual_carrier_pattern_lower_portable
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    {U : Type*} [Nonempty U] (E : Finset (U×U))
    (rank : U→ℕ) (hRank : ∀ e∈E,rank e.1<rank e.2)
    (Adj : U→U→Prop) (hSym : ∀ x y,Adj x y→Adj y x)
    (hE : ∀ e∈E,Adj e.1 e.2) (hT : ∀ x y z,Adj x y→Adj y z→¬Adj x z)
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hk : 2≤E.card) 
    (η : ℝ) (hη : 0<η) :
    ∀ᶠ i in atTop,∀ f : U↪(W i⊕Bool),
      (1-η)*(t4FreeB^E.card*(Fintype.card (W i⊕Bool):ℝ)^(-(E.card:ℝ)/2))≤
      weightedTest (actualPhysicalStaticMass (W i)) (fun G=>positiveHostHit G.1 (E.map (positiveEdgeEmbedding f))) := by
  filter_upwards [t4_actual_carrier_host_relative_portable hInf E.card hk η hη] with i hB
  intro f
  let H := E.map (positiveEdgeEmbedding f)
  have hC : H.card=E.card := card_map _
  have hh := hB H hC (t4_host_map_rank f E rank hRank)
    (fun x y z _ _ _=>t4_host_map_triangle_free f E Adj hSym hE hT x y z)
  let n := Fintype.card (W i)+2
  have hp : 0<(t4Nominal n)^E.card := by unfold t4Nominal n; positivity
  have hLower := (lt_div_iff₀ hp).mp (show 1-η <
    weightedTest (actualPhysicalStaticMass (W i)) (fun G=>positiveHostHit G.1 H)/(t4Nominal n)^E.card by
      linarith only [(abs_lt.mp hh).1])
  rw [t4_free_nominal_pow _ (by omega)] at hLower
  simpa only [Fintype.card_sum,Fintype.card_bool] using hLower.le

end
end JSP960.BookPrivateCavity.SameM

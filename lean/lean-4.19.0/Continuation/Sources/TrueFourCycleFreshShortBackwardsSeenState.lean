module

public import TrueFourCycleFreshShortNativeBackwardsRow
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

abbrev OffFreshBackwardState (G : Graph) := CutEdge G × Finset ℕ

abbrev OffFreshBackwardMove (G : Graph) (T : Finset Offer) :=
  Sigma (fun _ : CutFace T => CutEdge G)

def offFreshShortBackwardEnroll {G : Graph} {T : Finset Offer}
    (s : OffFreshBackwardState G) (b : OffFreshBackwardMove G T) :
    OffFreshBackwardState G :=
  (b.2,insert (degreeGateThird s.1.val b.1.val) s.2)

theorem off_fresh_short_backward_seen_grows_one {G : Graph} {T : Finset Offer}
    (s : OffFreshBackwardState G) (b : OffFreshBackwardMove G T) :
    (offFreshShortBackwardEnroll s b).2.card ≤ s.2.card+1 :=
  Finset.card_insert_le _ _

def offFreshShortBackwardOrdinary (G : Graph) (T : Finset Offer) (hw : ∀ τ∈T,Eligible G τ)
    (s : OffFreshBackwardState G) : Finset (OffFreshBackwardMove G T) :=
  offFreshShortBackwardChildren G T hw s.1
    (offFreshShortBackwardIncident G T hw s.1)

def offFreshShortBackwardForbidden (G : Graph) (T : Finset Offer)
    (hw : ∀ τ∈T,Eligible G τ) (M : ℕ) (s : OffFreshBackwardState G) :
    Finset (OffFreshBackwardMove G T) :=
  if s.2.card≤M then
    offFreshShortBackwardChildren G T hw s.1
      ((offFreshShortBackwardIncident G T hw s.1).filter
        (fun τ=>degreeGateThird s.1.val τ.val∈s.2))
  else ∅

theorem off_fresh_short_backward_forbidden_capped
    (G : Graph) (T : Finset Offer) (hw : ∀ τ∈T,Eligible G τ)
    (M : ℕ) (s : OffFreshBackwardState G) :
    (offFreshShortBackwardForbidden G T hw M s).card≤2*M := by
  by_cases h : s.2.card≤M
  · rw [offFreshShortBackwardForbidden,ite_eq_left h]
    refine (off_fresh_short_backward_forbidden_row_card G T hw s.1 _ s.2 ?_).trans
      (Nat.mul_le_mul_left 2 h)
    exact fun τ hτ=>(Finset.mem_filter.mp hτ).2
  · simp [offFreshShortBackwardForbidden,h]

theorem off_fresh_short_backward_seen_fold_growth {G : Graph} {T : Finset Offer}
    (L : List (OffFreshBackwardMove G T)) (s : OffFreshBackwardState G) :
    (L.foldl offFreshShortBackwardEnroll s).2.card≤s.2.card+L.length := by
  induction L generalizing s with
  | nil => simp
  | cons x L ih =>
    rw [List.foldl_cons,List.length_cons]
    exact (ih _).trans (by
      have h := off_fresh_short_backward_seen_grows_one s x
      omega)

/-- A single real bad physical birth is paid at one inverse h width,
even though every other step can carry its actual previously read
vertex set. This is the per-tag normalized bound on the real host. -/
theorem off_fresh_short_native_backward_tag_payment
    (N i : ℕ) (G : Graph) (hG : offDeepWheelGood N i G)
    (M k j : ℕ) (hj : j<k) (s : OffFreshBackwardState G)
    (hD : 0<wheelCutDensity N (lowerCommonM₀ N) i) :
    let D := wheelCutDensity N (lowerCommonM₀ N) i
    let δ := (N:ℝ)^(-offDeepA)
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(Finset.mem_filter.mp h).2
    ((offFreshBackwardTaggedCount (offFreshShortBackwardOrdinary G T hw)
      (offFreshShortBackwardForbidden G T hw M) offFreshShortBackwardEnroll k j s : ℕ):ℝ)/D^k≤
      (2*(M:ℝ)/D)*(2*(1+δ))^(k-1) := by
  intro D δ T hw
  let U := ⌊2*(1+δ)*D⌋₊
  have hδ : 0≤δ := by unfold δ; positivity
  have hU₀ : 0≤2*(1+δ)*D := by positivity
  have hUb : (U:ℝ)≤2*(1+δ)*D := Nat.floor_le hU₀
  have hU (v : OffFreshBackwardState G) : (offFreshShortBackwardOrdinary G T hw v).card≤U := by
    apply Nat.le_floor
    exact (off_fresh_short_same_native_backward_budgets N i G hG v.1 v.2).1
  have hh := off_fresh_backward_actual_tag_bound
    (offFreshShortBackwardOrdinary G T hw) (offFreshShortBackwardForbidden G T hw M)
    offFreshShortBackwardEnroll U (2*M) hU
    (off_fresh_short_backward_forbidden_capped G T hw M) k j hj s
  have hc : ((offFreshBackwardTaggedCount (offFreshShortBackwardOrdinary G T hw)
      (offFreshShortBackwardForbidden G T hw M) offFreshShortBackwardEnroll k j s : ℕ):ℝ)≤
      2*(M:ℝ)*(U:ℝ)^(k-1) := by exact_mod_cast hh
  apply (div_le_iff₀ (pow_pos hD k)).2
  refine hc.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hUb _) (by positivity)).trans_eq ?_)
  have hk : k=k-1+1 := by omega
  calc
    _ = (2*(M:ℝ)*(2*(1+δ))^(k-1))*D^(k-1) := by rw [mul_pow]; ring
    _ = _ := by
      rw [show D^k=D^(k-1)*D by rw [←pow_succ,←hk]]
      have hCancel : (2 * (M : ℝ) / D) * D = 2 * (M : ℝ) :=
        div_mul_cancel₀ _ (show D ≠ 0 from hD.ne')
      calc
        _ = ((2 * (M : ℝ) / D) * D) * (2 * (1 + δ)) ^ (k - 1) * D ^ (k - 1) := by
          rw [hCancel]
        _ = _ := by ring

end
end JSP960.TrueFourCycle

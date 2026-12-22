module

public import CriticalQueryPhysicalPairReplayFeasible
public import CriticalQueryProspectiveCap
@[expose] public section

/-! Numerical room for the frozen replay is provided by the host maximum
codegree, not by the law of actual labels. Before a valid pop, charging
all previously attempted rows loses at most K*B+J fresh neighbors. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem deterministic_full_host_fresh_debt
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H R : Finset V) (x : V) (hx : x∉H) (B : ℕ)
    (hB : ∀ u v,u≠v→codegreeOff G u v≤(B:ℝ)) :
    (neighbors G x).card≤
      (hostHits G x (actualUnseen G univ H R)).card+H.card*B+R.card := by
  let Z := neighbors G x
  let b := ∑ y∈H,(hostHits G y Z).card
  have hb : b≤H.card*B := by
    unfold b
    calc
      _≤∑ y∈H,B := by
        apply sum_le_sum
        intro y hy
        have hyx : y≠x := fun e=>hx (e ▸ hy)
        have hh := hB y x hyx
        rw [codegreeOff,ite_eq_right hyx] at hh
        exact_mod_cast hh
      _=_ := by simp
  have h₁ := exact_fresh_depletion G univ H R x
  have h₂ : ((Z∩R)\neighborUnion G univ H).card≤R.card :=
    card_le_card (sdiff_subset.trans inter_subset_right)
  change (hostHits G x (actualUnseen G univ H R)).card+b+
      ((Z∩R)\neighborUnion G univ H).card=
      Z.card+(b-(Z∩neighborUnion G univ H).card) at h₁
  change Z.card ≤ _
  omega

theorem deterministic_host_pop_numeric_room
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (x : V) (old : List V) (hQ : T.state.queue.current=x::old)
    (hX : x∉T.state.processed)
    (hU : T.state.unseen=actualUnseen G univ T.state.processed T.state.roots)
    (m : Fin (W+3)) (B Δ cap K J r : ℕ) (D : ℝ)
    (hB : ∀ u v,u≠v→codegreeOff G u v≤(B:ℝ))
    (hΔ : ∀ u,(neighbors G u).card≤Δ)
    (hK : T.state.processed.card≤K) (hJ : T.state.roots.card≤J)
    (hPopCount : m.val≤cap) (hQuota : cap≤T.quota) (hQuota' : T.quota≤r)
    (hDeg : cap+K*B+J≤(neighbors G x).card) (hD : D≤((neighbors G x).card:ℝ))
    (hHost : r+(K*Δ+J)+Δ≤Fintype.card V) :
    ordinalCountFeasible G T (some m) D ((K*B+J:ℕ):ℝ) := by
  have hL := deterministic_full_host_fresh_debt G T.state.processed T.state.roots x hX B hB
  rw [←hU] at hL
  have hLost : (neighbors G x).card≤(hostHits G x T.state.unseen).card+(K*B+J) := by
    have hh := Nat.mul_le_mul_right B hK
    omega
  have hPop : m.val≤(hostHits G x T.state.unseen).card := by omega
  have hVol := unseen_card_cap G (univ : Finset V) T.state.processed T.state.roots Δ
    (fun u _=>hΔ u)
  rw [←hU,card_univ] at hVol
  have hHost' : r+Δ≤T.state.unseen.card := by
    have H := Nat.mul_le_mul_right Δ hK
    omega
  have hSub : hostHits G x T.state.unseen⊆neighbors G x := filter_subset_filter _ (subset_univ _)
  have hFilt : hostHits G x T.state.unseen⊆T.state.unseen := filter_subset (G.Adj x) T.state.unseen
  have hBig : T.quota-m.val≤(T.state.unseen\hostHits G x T.state.unseen).card := by
    rw [card_sdiff_of_subset hFilt]
    have hh := (card_le_card hSub).trans (hΔ x)
    omega
  have hLost' : ((neighbors G x).card:ℝ)-((hostHits G x T.state.unseen).card:ℝ)≤((K*B+J:ℕ):ℝ) := by
    have h := (Nat.cast_le (α:=ℝ)).mpr hLost
    push_cast at h ⊢
    linarith only [h]
  unfold ordinalCountFeasible
  rw [hQ]
  exact ⟨hPop,hPopCount.trans hQuota,hBig,hD,hLost'⟩

#print axioms deterministic_host_pop_numeric_room
end
end JSP960.CriticalQuery.FixedSample

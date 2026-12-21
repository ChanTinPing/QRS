module

public import CriticalQueryTrueFIFOTranscript
public import CriticalQueryActualPopulationRate
public import CriticalQueryEagerPrivateReplay
@[expose] public section

/-!
# One deterministic prospective Bernoulli cap for the genuine fixed-size sample
All previously read neighborhoods, including failed bits, count against
the true unseen population. This cost is at most Δ times processed
vertices plus forced roots. Match the larger of this inverse-population
rate and the Perron-critical rate, preserving ν=1+O(1/R).
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem unseen_card_cap (G : SimpleGraph V) [DecidableRel G.Adj] (P D R : Finset V)
    (Δ : ℕ) (hΔ : ∀ x∈D,(hostHits G x P).card≤Δ) :
    P.card≤(actualUnseen G P D R).card+(D.card*Δ+R.card) := by
  have hN : (neighborUnion G P D).card≤D.card*Δ :=
    card_biUnion_le_card_mul _ _ _ hΔ
  let L := R∪neighborUnion G P D
  have hL : L.card≤R.card+D.card*Δ := (card_union_le _ _).trans (by omega)
  have he : P.card≤(P\L).card+L.card := by
    rw [card_sdiff_add_card]
    exact card_le_card subset_union_left
  change P.card≤(P\L).card+(_+_)
  omega

theorem true_FIFO_unseen_cap (G : SimpleGraph V) [DecidableRel G.Adj] (P S : Finset V)
    (hS : S⊆P) {T : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S (initialState P) ys T)
    (Δ K J : ℕ) (hΔ : ∀ x∈T.processed,(hostHits G x P).card≤Δ)
    (hK : T.processed.card≤K) (hJ : T.roots.card≤J) :
    P.card≤T.unseen.card+(K*Δ+J) := by
  have hw := (actual_fifo_from_initial G S P hS h).2.2.2
  have he := unseen_card_cap G P T.processed T.roots Δ hΔ
  rw [← hw] at he
  exact he.trans (Nat.add_le_add_left (Nat.add_le_add
    (Nat.mul_le_mul_right Δ hK) hJ) _)

theorem actual_bit_rate_le_prospective (r n N L k : ℝ)
    (hr : 0≤r) (hn : L<n) (hN : n-L≤N) (hk : k≤r) :
    k/N≤r/(n-L) := by
  have hp : 0<n-L := sub_pos.mpr hn
  have hNp : 0<N := hp.trans_le hN
  exact ((div_le_div_iff_of_pos_right hNp).mpr hk).trans (div_le_div_of_nonneg_left hr hp hN)

theorem prospective_perron_window (p Λ R a b q : ℝ)
    (hΛ : 0<Λ) (hR : 0<R) (ha : 0≤a) (hb : 0≤b)
    (hq : q≤b/R) (hRb : 2*b≤R) (hcenter : p*Λ≤1+a/R) :
    let pPlus := max (p/(1-q)) (1/Λ)
    1≤pPlus*Λ ∧ pPlus*Λ≤1+2*(a+b)/R := by
  let pPlus := max (p/(1-q)) (1/Λ)
  have hh : q≤1/2 := hq.trans ((div_le_iff₀ hR).mpr (by linarith))
  have hD : 0<1-q := by linarith
  have hI : (1/Λ)*Λ=1 := div_mul_cancel₀ _ hΛ.ne'
  change 1≤pPlus*Λ ∧ pPlus*Λ≤1+2*(a+b)/R
  refine ⟨?_,?_⟩
  · have hLow := mul_le_mul_of_nonneg_right (le_max_right (p/(1-q)) (1/Λ)) hΛ.le
    rwa [hI] at hLow
  · unfold pPlus
    rw [max_mul_of_nonneg _ _ hΛ.le,max_le_iff,hI]
    refine ⟨?_,le_add_of_nonneg_right (by positivity)⟩
    rw [show (p/(1-q))*Λ=(p*Λ)/(1-q) by ring]
    apply (div_le_iff₀ hD).mpr
    have hb1 : 0≤2*(a+b)/R := by positivity
    have he : (1+2*(a+b)/R)*(1-q)=1-q+(2*(a+b)/R)*(1-q) := by ring
    have hP := mul_le_mul_of_nonneg_left (show 1/2≤1-q by linarith) hb1
    have hd : (2*(a+b)/R)*(1/2)=(a+b)/R := by ring
    rw [he]
    rw [hd,add_div] at hP
    linarith

#print axioms true_FIFO_unseen_cap
#print axioms actual_bit_rate_le_prospective
#print axioms prospective_perron_window
end
end JSP960.CriticalQuery.FixedSample

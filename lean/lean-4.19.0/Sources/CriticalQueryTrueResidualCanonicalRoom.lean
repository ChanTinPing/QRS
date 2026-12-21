module

public import CriticalQueryTrueResidualCanonicalPotential
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem canonicalAdvance_pool_budget (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (a : Arrival (V:=V))
    (Δ : ℕ) (hOne : 1≤Δ) (hΔ : ∀ x,(neighbors G x).card≤Δ) :
    (canonicalAdvance G T a).quota≤T.quota ∧
      T.state.unseen.card≤(canonicalAdvance G T a).state.unseen.card+Δ := by
  cases hQ : T.state.queue.current <;> cases a with
  | none => simp [canonicalAdvance,hQ]
  | some H =>
    cases H with
    | inl B =>
      simp only [canonicalAdvance,hQ]
      first
      | exact ⟨le_rfl,Nat.le_add_right ..⟩
      | split
        next H =>
          rename_i x xs
          refine ⟨Nat.sub_le ..,?_⟩
          change T.state.unseen.card≤(T.state.unseen\hostHits G x T.state.unseen).card+Δ
          have hC := card_sdiff_add_card_eq_card (show hostHits G x T.state.unseen⊆T.state.unseen from filter_subset _ _)
          have hS : hostHits G x T.state.unseen⊆neighbors G x := filter_subset_filter _ (subset_univ _)
          have hD := (card_le_card hS).trans (hΔ x)
          omega
        next _ => simp
    | inr x =>
      simp only [canonicalAdvance,hQ]
      first
      | exact ⟨le_rfl,Nat.le_add_right ..⟩
      | split
        next H =>
          refine ⟨Nat.sub_le ..,?_⟩
          change T.state.unseen.card≤(T.state.unseen.erase x).card+Δ
          have hN := card_pos.mpr ⟨x,H.1⟩
          have hE := card_erase_of_mem H.1
          omega
        next _ => simp

theorem canonicalHistory_pool_budget (G : SimpleGraph V) [DecidableRel G.Adj]
    (T₀ : CanonicalCursor V) (h : List (Arrival (V:=V)))
    (Δ : ℕ) (hOne : 1≤Δ) (hΔ : ∀ x,(neighbors G x).card≤Δ) :
    (canonicalHistory G T₀ h).quota≤T₀.quota ∧
      T₀.state.unseen.card≤(canonicalHistory G T₀ h).state.unseen.card+h.length*Δ := by
  induction h with
  | nil => simp [canonicalHistory]
  | cons a h ih =>
    have H := canonicalAdvance_pool_budget G (canonicalHistory G T₀ h) a Δ hOne hΔ
    simp only [canonicalHistory,List.length_cons,Nat.add_mul,one_mul]
    exact ⟨H.1.trans ih.1,by omega⟩

theorem canonicalHistory_rate_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (T₀ : CanonicalCursor V) (h : List (Arrival (V:=V))) (n Δ : ℕ)
    (hOne : 1≤Δ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hN : n*Δ<T₀.state.unseen.card) (hi : h.length≤n) :
    ((canonicalHistory G T₀ h).quota:ℝ)/(canonicalHistory G T₀ h).state.unseen.card≤
      (T₀.quota:ℝ)/(T₀.state.unseen.card-n*Δ:ℕ) := by
  have H := canonicalHistory_pool_budget G T₀ h Δ hOne hΔ
  have hS := Nat.mul_le_mul_right Δ hi
  have hU : (T₀.state.unseen.card-n*Δ:ℕ)≤(canonicalHistory G T₀ h).state.unseen.card := by omega
  have hR : (0:ℝ)<(T₀.state.unseen.card-n*Δ:ℕ) := by exact_mod_cast (by omega : 0<T₀.state.unseen.card-n*Δ)
  exact (div_le_div_of_nonneg_right (by exact_mod_cast H.1) (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) hR (by exact_mod_cast hU))

end
end JSP960.CriticalQuery.FixedSample

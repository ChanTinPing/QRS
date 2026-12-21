module

public import SATDotMomentGridLedger
@[expose] public section

/-! Deterministic coverage of checked integer endpoints, then transfer
to the normalized real interval. Same-strip data are never mixed. -/
noncomputable section
namespace Response.SATSign.DotMoment
variable {J : Type}

def intervalChain (ends : J → ℤ×ℤ) (Q : ℤ) : ℤ → List J → Bool
  | lo,[] => decide (lo=Q)
  | lo,j::js => decide ((ends j).1=lo ∧ lo<(ends j).2) &&
      intervalChain ends Q (ends j).2 js

theorem intervalChain_real {ends : J → ℤ×ℤ} {Q lo : ℤ}
    {js : List J} {p : ℝ}
    (h : intervalChain ends Q lo js = true) (hl : lo<Q)
    (hp : (lo:ℝ)≤p ∧ p≤(Q:ℝ)) :
    ∃ j ∈ js, ((ends j).1:ℝ)≤p ∧ p≤((ends j).2:ℝ) := by
  induction js generalizing lo with
  | nil =>
    have e : lo=Q := of_decide_eq_true h
    omega
  | cons j js ih =>
    have h' := Bool.and_eq_true_iff.mp h
    have h₀ : (ends j).1=lo ∧ lo<(ends j).2 := of_decide_eq_true h'.1
    by_cases h₁ : p ≤ ((ends j).2:ℝ)
    · exact ⟨j,List.mem_cons_self,by rw [h₀.1]; exact hp.1,h₁⟩
    · have he : ((ends j).2:ℝ) < (Q:ℝ) := (lt_of_not_ge h₁).trans_le hp.2
      have hi : (ends j).2 < Q := by exact_mod_cast he
      obtain ⟨k,hk,hh⟩ := ih h'.2 hi ⟨(lt_of_not_ge h₁).le,hp.2⟩
      exact ⟨k,List.mem_cons_of_mem _ hk,hh⟩

theorem intervalChain_unit {ends : J → ℤ×ℤ} {Q : ℤ}
    {js : List J} {p : ℝ}
    (h : intervalChain ends Q 0 js=true) (hQ : 0<Q)
    (hp : 0≤p ∧ p≤1) :
    ∃ j ∈ js, ((ends j).1:ℝ)/(Q:ℝ)≤p ∧ p≤((ends j).2:ℝ)/(Q:ℝ) := by
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hp₀ : (0:ℝ) ≤ p*(Q:ℝ) := mul_nonneg hp.1 hQ'.le
  have hp₁ : p*(Q:ℝ) ≤ (Q:ℝ) := mul_le_of_le_one_left hQ'.le hp.2
  obtain ⟨j,hj,hj₀,hj₁⟩ := intervalChain_real h hQ (p:=p*(Q:ℝ))
    ⟨by exact_mod_cast hp₀,hp₁⟩
  exact ⟨j,hj,(div_le_iff₀ hQ').2 hj₀,(le_div_iff₀ hQ').2 hj₁⟩

#print axioms intervalChain_real
#print axioms intervalChain_unit
end Response.SATSign.DotMoment


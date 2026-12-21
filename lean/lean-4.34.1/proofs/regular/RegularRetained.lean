module

public import RegularMenuRule
public import RegularLiftCycle
@[expose] public section

/-! A retained tape already witnesses a colouring. An underlying
residual cycle would give a forbidden socket prescription. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

open Marked

variable {d k : ℕ} (E : Ensemble) (τ : (n : ℕ) → socket n (d+1) → socket n (d+1))
    (project : (n : ℕ) → E.Sample n → Config (d+1) n)
    (tape : (n : ℕ) → E.Sample n → Fin n → Word k (d+1))

theorem retained_colourable
    (hr : records E τ project (readBan E tape (menuRule k (d+1))))
    (pairs : ∀ᶠ n in admissible (d+1), Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i)
    (ht : ∀ᶠ n in admissible (d+1), ∀ ω, E.keep n ω →
      viable (tape n ω) ∧ agrees (tape n ω) (mate (τ n) (project n ω))) :
    ∀ᶠ n in admissible (d+1), ∀ ω, E.keep n ω →
      ∃ G, realizes G (mate (τ n) (project n ω)) ∧ G.Colorable k := by
  filter_upwards [pairs,ht] with n hn h ω hw
  obtain ⟨G,hG⟩ := retained_simple E τ project tape hr hw hn.1 hn.2
  obtain ⟨live,pair⟩ := h ω hw
  obtain ⟨M,ok,lists⟩ := tape_warnings _ hG live pair
  refine ⟨G,hG,Response.Regular.colorable ok ?_⟩
  by_contra cyc
  obtain ⟨i,P,hp,hit,edges⟩ := lift_cycle hG (residual G M)
    ⟨Subtype.val,Subtype.val_injective⟩ (fun _ _ h => h.1) cyc
  apply no_ban E τ project tape hr hw (i+2) P hp hit
  refine Or.inr fun e he => ?_
  obtain ⟨a,b,hab,ha,hb⟩ := edges e he
  obtain ⟨c,hc,hc'⟩ := hab.2
  rw [← ha,← hb]
  exact ⟨c,(lists a.val c).mp hc,(lists b.val c).mp hc'⟩

#print axioms retained_colourable
end Response.Regular.PairingLimit

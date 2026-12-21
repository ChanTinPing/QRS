module

public import Response.ER.Leaf
public import Response.ER.Consequences
@[expose] public section
open Equiv Finset Real Set Filter Response.Regular
open scoped Classical
noncomputable section
namespace Response.ER
open Profile

namespace Warning
variable {V : Type} {m k : ℕ}

def mate (i : Slots m) : Slots m := (i.1,!i.2)

def network (w : Slots m → V) (e : Perm (Slots m)) : Net (Slots m) V where
  src := w
  rev i := e (mate (e.symm i))
  turn i := by simp [mate]

theorem mate_ne (w : Slots m → V) (e : Perm (Slots m)) (i : Slots m) :
    (network w e).rev i ≠ i := by
  intro he
  have h := congrArg e.symm he
  simp only [network,Equiv.symm_apply_apply] at h
  have hh := congrArg Prod.snd h
  simp [mate] at hh

def defects (w : Slots m → V) (e : Perm (Slots m)) (a : Slots m → Option (Fin k)) :=
  univ.filter fun i : Fin m =>
    (network w e).exposed a (w (e (i,false))) ∧ (network w e).exposed a (w (e (i,true)))

theorem realization [Fintype V] (w : Slots m → V) (e : Perm (Slots m))
    (a : Slots m → Option (Fin k)) (h : V → Option (Fin k))
    (ha : (network w e).Valid a h) :
    ∃ f : V → Fin k, (network w e).extendsList a f ∧
      Delay.conflicts (read (w ∘ e)) f ⊆ defects w e a := by
  obtain ⟨f,hf,he⟩ := Net.extend ha (mate_ne w e)
  refine ⟨f,hf,?_⟩
  intro i hi
  have hn : (network w e).dst (e (i,false)) = w (e (i,true)) := by
    simp [Net.dst,network,mate]
  have hc := (mem_filter.mp hi).2
  have h₀ := he (e (i,false)) (by rw [hn]; exact hc)
  rw [hn] at h₀
  exact mem_filter.mpr ⟨mem_univ _,h₀⟩
end Warning

/-- Actual sets of surviving socket assignments, counted with unit weights. -/
def WarningCounts (k : ℕ) (d : ℝ) :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ [Nontrivial (Fin n)],
    ∃ (m r K : ℕ) (w : Slots m → Fin n) (h : Fin n → Fin K) (val : Fin K → ℕ)
      (p : Probe.Law (Fin K)) (P : Perm (Slots m) → Finset (Slots m → Option (Fin k))),
      let Z := fun e => ((P e).card:ℝ)
      |(m:ℝ) - d/2*n| ≤ η*n ∧ (r:ℝ) ≤ η*n ∧
      Function.Injective val ∧ histogram w = val ∘ h ∧ Typical (Fin n) p (histogram h) ∧
      n * penalty d p val + K * log ((n:ℝ)+1) ≤ n*η ∧
      (∀ e, ∀ a ∈ P e, (∃ c, (Warning.network w e).Valid a c) ∧ (Warning.defects w e a).card ≤ r) ∧
      exp (n*score k d - n*η) ≤ mean (permWeight m) Z ∧
      second (permWeight m) Z ≤ exp (n*score k d + n*η)^2 + exp (n*η) * √(second (permWeight m) Z)


theorem WarningCounts.pair {k : ℕ} {d : ℝ} (h : WarningCounts k d) : PairCounts k d := by
  intro η hη
  filter_upwards [h η hη] with n hn
  intro inst
  obtain ⟨m,r,K,w,b,val,p,P,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := hn
  refine ⟨m,r,K,w,b,val,p,fun e => ((P e).card:ℝ),h₁,h₂,h₃,h₄,h₅,h₆,?_,h₈,h₉⟩
  intro e he
  change ((P e).card:ℝ) ≠ 0 at he
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast he : (P e).card ≠ 0))
  obtain ⟨⟨c,hc⟩,hdef⟩ := h₇ e a ha
  obtain ⟨f,_,hf⟩ := Warning.realization w e a c hc
  exact ⟨f,(Finset.card_le_card hf).trans hdef⟩
theorem of_warnings
    (h : ∀ᶠ k : ℕ in atTop, ∀ d ∈ Icc (left k) (right k), 0 < score k d → WarningCounts k d) :
    largeColourThreshold ∧ (∀ᶠ k : ℕ in atTop, fixedSides k) ∧
    (∀ᶠ d : ℝ in atTop, ∃ k, location d k) := by
  apply consequences
  filter_upwards [h] with k hk
  exact fun d hd hs => (hk d hd hs).pair
end Response.ER

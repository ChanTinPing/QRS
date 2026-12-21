module

public import SATEnergyFiniteFormulaClock
@[expose] public section

/-!
# Radius bookkeeping for the actual capped variable rule

The active-clause restriction changes no actual mark, sign or label.
All predecessor ports at an internal variable are still read on the
same history. The final radius theorem can cut away exterior clauses
without assuming that omitted supports are independent.
-/
noncomputable section
open Set
namespace Response.SATModel.EnergyBridge.RepairClockInput

variable {V C : Type} (W : RepairClockInput V C)

def restricted (S : Set C) : RepairClockInput V C :=
  { W with active := fun c => W.active c ∧ c∈S }

def Supported (H : Hist C) : Prop := ∀ e t,H e t → W.active e.1

def Near (c d : C) : Prop :=
  W.active d ∧ ∃ j k : Fin 3,(W.port c j).1=(W.port d k).1

def ClocksAgree (H K : Hist C) (S : Set C) : Prop :=
  ∀ e : C × Fin 3, e.1∈S → ∀ t,H e t=K e t

theorem supported_of_restrict {S : Set C} {H : Hist C} (h : (W.restricted S).Supported H) :
    W.Supported H := fun e t he => (h e t he).1

theorem restricted_request_eq {inside scope : Set C} {H K : Hist C}
    (hH : W.Supported H) (hK : (W.restricted inside).Supported K)
    (hA : ClocksAgree H K scope) (e : C × Fin 3)
    (hN : ∀ d,W.Near e.1 d → d∈scope) :
    W.request H e = (W.restricted inside).request K e := by
  funext t b
  apply propext
  change (W.proposal _ t _ ∨ ∃ v,W.route v e b ∧ H v t) ↔
    (W.proposal _ t _ ∨ ∃ v,W.route v e b ∧ K v t)
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨v,hv,hp⟩
    have hn : W.Near e.1 v.1 := ⟨hH v t hp,e.2,v.2,hv.2.1.symm⟩
    exact ⟨v,hv,hA v (hN _ hn) t ▸ hp⟩
  · rintro ⟨v,hv,hp⟩
    have hn : W.Near e.1 v.1 := ⟨(hK v t hp).1,e.2,v.2,hv.2.1.symm⟩
    exact ⟨v,hv,(hA v (hN _ hn) t).symm ▸ hp⟩

theorem restricted_ready_eq {inside scope : Set C} {H K : Hist C}
    (hH : W.Supported H) (hK : (W.restricted inside).Supported K)
    (hA : ClocksAgree H K scope) (e : C × Fin 3)
    (he : e.1∈inside) (hN : ∀ d,W.Near e.1 d → d∈scope)
    (r : ℕ) (k : Fin 3) :
    W.ready H r e k = (W.restricted inside).ready K r e k := by
  have h (j : Fin 3) : W.request H (e.1,j) = (W.restricted inside).request K (e.1,j) :=
    W.restricted_request_eq hH hK hA (e.1,j) hN
  unfold ready
  simp_rw [h]
  change (W.active e.1 ∧ _) = ((W.active e.1 ∧ e.1∈inside) ∧ _)
  simp only [he,and_true]
  rfl

theorem restricted_seed_eq {inside scope : Set C} {H K : Hist C}
    (hH : W.Supported H) (hK : (W.restricted inside).Supported K)
    (hA : ClocksAgree H K scope) (e : C × Fin 3)
    (he : e.1∈inside) (hN : ∀ d,W.Near e.1 d → d∈scope) (r : ℕ) :
    W.seed H r e = (W.restricted inside).seed K r e := by
  unfold seed
  simp_rw [W.restricted_ready_eq hH hK hA e he hN r]
  rfl

theorem restricted_follow_eq {inside scope : Set C} {H K : Hist C}
    (hH : W.Supported H) (hK : (W.restricted inside).Supported K)
    (hA : ClocksAgree H K scope) (e : C × Fin 3)
    (he : e.1∈inside) (hN : ∀ d,W.Near e.1 d → d∈scope) (r : ℕ) (v : C × Fin 3) :
    W.follow H r v e = (W.restricted inside).follow K r v e := by
  unfold follow
  simp_rw [W.restricted_ready_eq hH hK hA e he hN r]
  rfl

theorem graphSeed_active {H : Hist C} {r : ℕ} {e : C × Fin 3}
    (h : W.seed H r e) : W.active e.1 := by
  obtain ⟨_,h,_⟩ := h
  exact h.1

theorem graphFollow_active {H : Hist C} {r : ℕ} {v e : C × Fin 3}
    (h : W.follow H r v e) : W.active e.1 := by
  obtain ⟨_,h,_⟩ := h
  exact h.1

theorem graphPath_active {H : Hist C} {r m : ℕ} {e : C × Fin 3}
    (h : pathSupports (W.seed H r) (W.follow H r) m e) : W.active e.1 := by
  cases m with
  | zero => exact h.elim
  | succ m =>
    rcases h with h|⟨v,_,hf⟩
    · exact W.graphSeed_active h
    · exact W.graphFollow_active hf

theorem graphFollow_near {H : Hist C} {r : ℕ} {v e : C × Fin 3}
    (hv : W.active v.1) (h : W.follow H r v e) : W.Near e.1 v.1 := by
  obtain ⟨k,_,h⟩ := h
  exact ⟨hv,k,v.2,h.2.1.symm⟩

theorem graphWrite_supported (H : Hist C) (r m : ℕ) (h : W.Supported H) :
    W.Supported (W.write r m H) := by
  intro e t he
  by_cases ht : t=r
  · have hp : pathSupports (W.seed H r) (W.follow H r) m e := by
      unfold write at he
      rwa [ite_eq_left ht] at he
    exact W.graphPath_active hp
  · unfold write at he
    rw [ite_eq_right ht] at he
    exact h _ _ he

#print axioms restricted_request_eq
#print axioms restricted_follow_eq
#print axioms graphWrite_supported
end Response.SATModel.EnergyBridge.RepairClockInput

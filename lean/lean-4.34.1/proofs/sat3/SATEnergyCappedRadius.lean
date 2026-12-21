module

public import SATEnergyClockViewLocal
@[expose] public section

/-!
# An explicit clause-neighborhood radius for a fixed path-cap program

From the incident clauses of the tested variable, the sum of the path
search caps is a safe clause-adjacency radius. Cutting every other
clause gives the same value. This is deterministic and applies both
to the planted tree and to a finite formula, including cycles.
-/
noncomputable section
open Set
namespace Response.SATModel.EnergyBridge.RepairClockInput

variable {V C : Type} (W : RepairClockInput V C)

def clauseBall (P : RepairClockInput V C) (v : V) : ℕ → Set C
  | 0 => {c | P.active c ∧ ∃ j : Fin 3,(P.port c j).1=v}
  | n+1 => clauseBall P v n ∪ {d | ∃ c ∈ clauseBall P v n,P.Near c d}

theorem ball_mono (v : V) {p q : ℕ} (h : p≤q) :
    W.clauseBall v p ⊆ W.clauseBall v q := by
  induction q,h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ q _ ih =>
    intro c hc
    exact Or.inl (ih hc)

theorem ball_adj (v : V) {c d : C} {n : ℕ} (hc : c∈W.clauseBall v n) (hd : W.Near c d) :
    d∈W.clauseBall v (n+1) :=
  Or.inr ⟨c,hc,hd⟩

theorem path_restrict_at (v : V) {S : Set C} {H K : Hist C}
    (hH : W.Supported H) (hK : (W.restricted S).Supported K) (r m d : ℕ)
    (hKeep : W.clauseBall v (d+m) ⊆ S)
    (hEq : ClocksAgree H K (W.clauseBall v (d+m)))
    (e : C × Fin 3) (he : e.1∈W.clauseBall v d) :
    pathSupports (W.seed H r) (W.follow H r) m e =
      pathSupports ((W.restricted S).seed K r) ((W.restricted S).follow K r) m e := by
  induction m generalizing d e with
  | zero => rfl
  | succ m ih =>
    have hB : W.clauseBall v (d+1) ⊆ W.clauseBall v (d+(m+1)) := W.ball_mono v (by omega)
    have he' : e.1∈S := hKeep (hB (W.ball_mono v (Nat.le_succ d) he))
    have hN (c : C) (hc : W.Near e.1 c) : c∈W.clauseBall v (d+(m+1)) :=
      hB (W.ball_adj v he hc)
    have hS := W.restricted_seed_eq hH hK hEq e he' hN r
    have hF (e' : C × Fin 3) := W.restricted_follow_eq hH hK hEq e he' hN r e'
    have hStep (e' : C × Fin 3) (hNear : W.Near e.1 e'.1) :
        pathSupports (W.seed H r) (W.follow H r) m e' =
          pathSupports ((W.restricted S).seed K r) ((W.restricted S).follow K r) m e' := by
      have hm : d+1+m=d+(m+1) := by omega
      exact ih (d+1) (by rwa [hm]) (by rwa [hm]) e' (W.ball_adj v he hNear)
    apply propext
    change (W.seed H r e ∨ ∃ e',pathSupports (W.seed H r) (W.follow H r) m e' ∧ W.follow H r e' e) ↔
      ((W.restricted S).seed K r e ∨ ∃ e',
        pathSupports ((W.restricted S).seed K r) ((W.restricted S).follow K r) m e' ∧
          (W.restricted S).follow K r e' e)
    rw [hS]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨e',hP,hf⟩
      have hn := W.graphFollow_near (W.graphPath_active hP) hf
      exact ⟨e',hStep e' hn ▸ hP,hF e' ▸ hf⟩
    · rintro ⟨e',hP,hf⟩
      have hF' : W.follow H r e' e := (hF e').symm ▸ hf
      have hAct := ((W.restricted S).graphPath_active hP).1
      have hn := W.graphFollow_near hAct hF'
      exact ⟨e',(hStep e' hn).symm ▸ hP,hF'⟩

theorem write_restrict_at (v : V) {S : Set C} {H K : Hist C}
    (hH : W.Supported H) (hK : (W.restricted S).Supported K) (r m d : ℕ)
    (hKeep : W.clauseBall v (d+m) ⊆ S)
    (hEq : ClocksAgree H K (W.clauseBall v (d+m))) :
    ClocksAgree (W.write r m H) ((W.restricted S).write r m K) (W.clauseBall v d) := by
  intro e he t
  by_cases ht : t=r
  · simp only [write,ite_eq_left ht]
    exact W.path_restrict_at v hH hK r m d hKeep hEq e he
  · simp only [write,ite_eq_right ht]
    exact hEq e (W.ball_mono v (Nat.le_add_right _ _) he) t

theorem replay_restrict_at (v : V) {S : Set C} {H K : Hist C}
    (hH : W.Supported H) (hK : (W.restricted S).Supported K) (r d : ℕ) (caps : List ℕ)
    (hKeep : W.clauseBall v (d+caps.sum) ⊆ S)
    (hEq : ClocksAgree H K (W.clauseBall v (d+caps.sum))) :
    ClocksAgree (W.replay r caps H) ((W.restricted S).replay r caps K) (W.clauseBall v d) := by
  induction caps generalizing r H K with
  | nil => simpa [replay] using hEq
  | cons m caps ih =>
    have hx : d+caps.sum+m=d+(m::caps).sum := by simp only [List.sum_cons]; omega
    have ht : d+caps.sum≤d+(m::caps).sum := by simp only [List.sum_cons]; omega
    change ClocksAgree (W.replay (r+1) caps (W.write r m H))
      ((W.restricted S).replay (r+1) caps ((W.restricted S).write r m K)) (W.clauseBall v d)
    apply ih (W.graphWrite_supported H r m hH) ((W.restricted S).graphWrite_supported K r m hK)
      (r+1) (fun c hc => hKeep (W.ball_mono v ht hc))
    exact W.write_restrict_at v hH hK r m (d+caps.sum) (by rwa [hx]) (by rwa [hx])

theorem graphReplay_supported (r : ℕ) (caps : List ℕ) (H : Hist C) (h : W.Supported H) :
    W.Supported (W.replay r caps H) := by
  induction caps generalizing r H with
  | nil => exact h
  | cons m caps ih => exact ih (r+1) (W.write r m H) (W.graphWrite_supported H r m h)

theorem variableReq_restrict_at (v : V) {S : Set C} {H K : Hist C}
    (hH : W.Supported H) (hK : (W.restricted S).Supported K)
    (hEq : ClocksAgree H K (W.clauseBall v 0)) :
    W.variableReq H v = (W.restricted S).variableReq K v := by
  funext t b
  apply propext
  change (W.proposal v t b ∨ ∃ e : C × Fin 3,(W.port e.1 e.2).1=v ∧ (W.port e.1 e.2).2=b ∧ H e t) ↔
    (W.proposal v t b ∨ ∃ e : C × Fin 3,(W.port e.1 e.2).1=v ∧ (W.port e.1 e.2).2=b ∧ K e t)
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨e,hv,hb,ht⟩
    exact ⟨e,hv,hb,hEq e ⟨hH e t ht,e.2,hv⟩ t ▸ ht⟩
  · rintro ⟨e,hv,hb,ht⟩
    exact ⟨e,hv,hb,(hEq e ⟨(hK e t ht).1,e.2,hv⟩ t).symm ▸ ht⟩

theorem assign_capped_radius (v : V) (caps : List ℕ) :
    W.assign caps v = (W.restricted (W.clauseBall v caps.sum)).assign caps v := by
  let S := W.clauseBall v caps.sum
  let H : Hist C := fun _ _ => False
  have hH : W.Supported H := fun _ _ hf => hf.elim
  have hK : (W.restricted S).Supported H := fun _ _ hf => hf.elim
  have hEq : ClocksAgree (W.replay 0 caps H) ((W.restricted S).replay 0 caps H) (W.clauseBall v 0) :=
    W.replay_restrict_at v hH hK 0 0 caps (by simp [S]) (fun _ _ _ => rfl)
  have hr := W.variableReq_restrict_at v (W.graphReplay_supported 0 caps H hH)
    ((W.restricted S).graphReplay_supported 0 caps H hK) hEq
  unfold assign assignFrom
  change (match W.hard v with | some b => b | none => clockBit _ (W.variableReq (W.replay 0 caps H) v) _ _) = _
  rw [hr]
  rfl

#print axioms path_restrict_at
#print axioms assign_capped_radius
end Response.SATModel.EnergyBridge.RepairClockInput

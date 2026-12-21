module

public import SATEnergyClauseClockView
@[expose] public section

/-! Rooting a non-root clause at a fresh port can give an arbitrary
entrance index. We extend clock views by an independent permutation of
the three slots for each clause; the clock recursion is unchanged. -/
noncomputable section
namespace Response.SATModel.EnergyBridge.RepairClockInput

variable {V C V' C' : Type} {W : RepairClockInput V C} {T : RepairClockInput V' C'}

structure SlotView (W : RepairClockInput V C) (T : RepairClockInput V' C') where
  vars : V ↪ V'
  clauses : C ↪ C'
  slots : C → Equiv.Perm (Fin 3)
  ports : ∀ c j,T.port (clauses c) (slots c j) = (vars (W.port c j).1,(W.port c j).2)
  active : ∀ c,T.active (clauses c) ↔ W.active c
  covers : ∀ c,T.active c → ∃ d,clauses d=c
  hard : ∀ v,T.hard (vars v)=W.hard v
  row : ∀ v r,T.row (vars v) r=W.row v r
  fallback : ∀ v,T.fallback (vars v)=W.fallback v

namespace SlotView

variable (I : SlotView W T)

def edge (e : C × Fin 3) : C' × Fin 3 := (I.clauses e.1,I.slots e.1 e.2)

def agrees (H : Hist C) (K : Hist C') : Prop := ∀ e r,H e r=K (I.edge e) r

theorem edge_port (e : C × Fin 3) :
    T.port (I.edge e).1 (I.edge e).2 = (I.vars (W.port e.1 e.2).1,(W.port e.1 e.2).2) :=
  I.ports _ _

theorem edge_of_active {e : C' × Fin 3} (he : T.active e.1) : ∃ v,I.edge v=e := by
  rcases I.covers e.1 he with ⟨c,hc⟩
  exact ⟨(c,(I.slots c).symm e.2), Prod.ext hc ((I.slots c).apply_symm_apply _)⟩

theorem proposal_eq (v : V) (r : ℕ) (b : Bool) :
    T.proposal (I.vars v) r b = W.proposal v r b := by simp [proposal,I.row]

theorem route_eq (e v : C × Fin 3) (b : Bool) :
    T.route (I.edge v) (I.edge e) b = W.route v e b := by
  unfold route
  rw [I.edge_port,I.edge_port]
  change (I.clauses v.1 ≠ I.clauses e.1 ∧ I.vars (W.port v.1 v.2).1 = I.vars (W.port e.1 e.2).1 ∧ _) = _
  have hc : (I.clauses v.1 ≠ I.clauses e.1) ↔ v.1 ≠ e.1 := not_congr I.clauses.injective.eq_iff
  rw [hc,I.vars.injective.eq_iff]

theorem request_eq {H : Hist C} {K : Hist C'} (hK : T.Supported K) (h : I.agrees H K)
    (e : C × Fin 3) : T.request K (I.edge e) = W.request H e := by
  funext t b
  unfold request
  simp only [I.edge_port,I.proposal_eq]
  apply propext
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨u,hu,hK'⟩
    rcases I.edge_of_active (hK u t hK') with ⟨v,hv⟩
    subst u
    exact ⟨v,I.route_eq e v b ▸ hu,(h v t).symm ▸ hK'⟩
  · rintro ⟨v,hv,hH'⟩
    exact ⟨I.edge v,(I.route_eq e v b).symm ▸ hv,h v t ▸ hH'⟩

theorem tie_eq (e : C × Fin 3) : T.tie (I.edge e) = W.tie e := by
  funext r
  simp only [tie,I.edge_port,I.row]

theorem default_eq (e : C × Fin 3) : T.default (I.edge e) = W.default e := by
  simp only [default,I.edge_port,I.fallback]

theorem nohard_eq (c : C) : T.noHard (I.clauses c) = W.noHard c := by
  unfold noHard
  apply propext
  rw [(I.slots c).surjective.forall]
  simp only [I.ports,I.hard]

theorem soft_eq (e : C × Fin 3) : T.soft (I.edge e) = W.soft e := by
  simp only [soft,I.edge_port,I.hard]

theorem ready_eq {H : Hist C} {K : Hist C'} (hK : T.Supported K) (h : I.agrees H K)
    (r : ℕ) (e : C × Fin 3) (k : Fin 3) :
    T.ready K r (I.edge e) (I.slots e.1 k) = W.ready H r e k := by
  unfold ready
  rw [(I.slots e.1).surjective.forall]
  change (T.active (I.clauses e.1) ∧ T.noHard (I.clauses e.1) ∧ T.soft (I.edge e) ∧
    I.slots e.1 k ≠ I.slots e.1 e.2 ∧ T.soft (I.edge (e.1,k)) ∧ firstClock r (T.request K (I.edge (e.1,k)))=r ∧
    ∀ l,I.slots e.1 l ≠ I.slots e.1 k → I.slots e.1 l ≠ I.slots e.1 e.2 → T.soft (I.edge (e.1,l)) →
      firstClock r (T.request K (I.edge (e.1,l)))<r ∧
        clockBit r (T.request K (I.edge (e.1,l))) (T.tie (I.edge (e.1,l)))
          (T.default (I.edge (e.1,l)))=false) = _
  simp_rw [I.request_eq hK h,I.tie_eq,I.default_eq,I.soft_eq,I.nohard_eq]
  simp only [I.active,ne_eq,Equiv.apply_eq_iff_eq]

theorem seed_eq {H : Hist C} {K : Hist C'} (hK : T.Supported K) (h : I.agrees H K)
    (r : ℕ) (e : C × Fin 3) :
    T.seed K r (I.edge e) = W.seed H r e := by
  unfold seed
  rw [(I.slots e.1).surjective.exists]
  simp only [I.ready_eq hK h]
  change (∃ k,W.ready H r e k ∧ T.proposal (T.port (I.clauses e.1) (I.slots e.1 k)).1 r
    (frameBit (T.port (I.clauses e.1) (I.slots e.1 k)).2 false)) = _
  simp only [I.ports,I.proposal_eq]

theorem follow_eq {H : Hist C} {K : Hist C'} (hK : T.Supported K) (h : I.agrees H K)
    (r : ℕ) (e v : C × Fin 3) :
    T.follow K r (I.edge v) (I.edge e) = W.follow H r v e := by
  unfold follow
  rw [(I.slots e.1).surjective.exists]
  simp only [I.ready_eq hK h]
  change (∃ k,W.ready H r e k ∧ T.route (I.edge v) (I.edge (e.1,k)) false) = _
  simp only [I.route_eq]

theorem path_eq {H : Hist C} {K : Hist C'} (hK : T.Supported K) (h : I.agrees H K)
    (r m : ℕ) (e : C × Fin 3) :
    pathSupports (T.seed K r) (T.follow K r) m (I.edge e) =
      pathSupports (W.seed H r) (W.follow H r) m e := by
  induction m generalizing e with
  | zero => rfl
  | succ m ih =>
    apply propext
    change (T.seed K r (I.edge e) ∨ ∃ u,pathSupports (T.seed K r) (T.follow K r) m u ∧
      T.follow K r u (I.edge e)) ↔
        (W.seed H r e ∨ ∃ v,pathSupports (W.seed H r) (W.follow H r) m v ∧ W.follow H r v e)
    rw [I.seed_eq hK h]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨u,hu,hf⟩
      rcases I.edge_of_active (T.graphPath_active hu) with ⟨v,hv⟩
      subst u
      exact ⟨v,ih v ▸ hu,I.follow_eq hK h r e v ▸ hf⟩
    · rintro ⟨v,hv,hf⟩
      exact ⟨I.edge v,(ih v).symm ▸ hv,(I.follow_eq hK h r e v).symm ▸ hf⟩

theorem replay_agrees {H : Hist C} {K : Hist C'} (hK : T.Supported K) (h : I.agrees H K)
    (r : ℕ) (caps : List ℕ) : I.agrees (W.replay r caps H) (T.replay r caps K) := by
  induction caps generalizing H K r with
  | nil => exact h
  | cons m cs ih =>
    change I.agrees (W.replay (r+1) cs (W.write r m H)) (T.replay (r+1) cs (T.write r m K))
    apply ih (T.graphWrite_supported K r m hK)
    intro e t
    by_cases ht : t=r
    · simp only [write,ite_eq_left ht]
      exact (I.path_eq hK h r m e).symm
    · simp only [write,ite_eq_right ht]
      exact h e t

theorem variableReq_eq {H : Hist C} {K : Hist C'} (hK : T.Supported K) (h : I.agrees H K) (v : V) :
    T.variableReq K (I.vars v) = W.variableReq H v := by
  funext r b
  unfold variableReq
  rw [I.proposal_eq]
  apply propext
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨u,hv,hb,hK'⟩
    rcases I.edge_of_active (hK u r hK') with ⟨e,he⟩
    subst u
    rw [I.edge_port] at hv hb
    exact ⟨e,I.vars.injective hv,hb,(h e r).symm ▸ hK'⟩
  · rintro ⟨e,hv,hb,hH⟩
    refine ⟨I.edge e,?_,?_,h e r ▸ hH⟩
    · rw [I.edge_port]
      exact congrArg I.vars hv
    · rwa [I.edge_port]

theorem assign_eq (caps : List ℕ) (v : V) :
    T.assign caps (I.vars v) = W.assign caps v := by
  let H : Hist C := fun _ _ => False
  let K : Hist C' := fun _ _ => False
  have h₀ : T.Supported K := fun _ _ h => h.elim
  have h₁ : I.agrees H K := fun _ _ => rfl
  have hR := I.replay_agrees h₀ h₁ 0 caps
  have hK := T.graphReplay_supported 0 caps K h₀
  have hv := I.variableReq_eq hK hR v
  unfold assign assignFrom
  change (match T.hard (I.vars v) with
    | some b => b
    | none => clockBit _ (T.variableReq (T.replay 0 caps K) (I.vars v))
                 (fun t => (T.row (I.vars v) t).2) (T.fallback (I.vars v))) = _
  simp_rw [I.hard,hv,I.row,I.fallback]
  rfl

theorem failure_eq (caps : List ℕ) (c : C) :
    T.clauseFailure caps (I.clauses c) = W.clauseFailure caps c := by
  unfold clauseFailure
  rw [(I.slots c).surjective.forall]
  simp only [I.ports,I.assign_eq]

#print axioms failure_eq
#print axioms request_eq
#print axioms path_eq
#print axioms assign_eq
end SlotView
end Response.SATModel.EnergyBridge.RepairClockInput

end

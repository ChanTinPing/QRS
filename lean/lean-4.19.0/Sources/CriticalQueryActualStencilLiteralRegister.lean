module

public import CriticalQueryActualStencilHostDomination
@[expose] public section

/-! A single deterministic connector register reads only its named
literal birth ordinals. The anchor and all intermediate labels are
taken from the chronological FIFO tape, not a surrogate walk tape. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

structure LiteralConnectorSpec (F : AbstractOrdinalFIFO) (V : Type*) where
  steps : ℕ
  chain : OrdinalAncestryChain F steps
  target : V
  pin : Option V
  rootStart : Bool
  cost : ℝ

def LiteralConnectorSpec.allowed {F : AbstractOrdinalFIFO} (c : LiteralConnectorSpec F V) (x : V) : Prop :=
  match c.pin with
  | none => True
  | some v => x=v

instance {F : AbstractOrdinalFIFO} (c : LiteralConnectorSpec F V) (x : V) : Decidable (c.allowed x) := by
  unfold LiteralConnectorSpec.allowed
  cases c.pin <;> infer_instance

def LiteralConnectorSpec.anchor {F : AbstractOrdinalFIFO} (c : LiteralConnectorSpec F V) : ℕ :=
  c.chain.vertex 0

def LiteralConnectorSpec.register {F : AbstractOrdinalFIFO} (c : LiteralConnectorSpec F V)
    (d : V) (ls : List V) : ConnectorState V :=
  if c.anchor < ls.length then
    if c.allowed (ls.getD c.anchor d) then
      .active (c.steps-ordinalChainProgress c.chain ls.length)
        (ls.getD (c.chain.vertex (ordinalChainPosition c.chain ls.length)) d)
    else .failed
  else .waiting

def LiteralConnectorSpec.touches {F : AbstractOrdinalFIFO} (c : LiteralConnectorSpec F V) (k : ℕ) : Prop :=
  (c.rootStart=true ∧ c.anchor=k) ∨ ∃ i : Fin c.steps,c.chain.vertex i.succ=k

omit [DecidableEq V] in
theorem literal_connector_anchor_older_than_advance {F : AbstractOrdinalFIFO}
    (c : LiteralConnectorSpec F V) (i : Fin c.steps) :
    c.anchor < c.chain.vertex i.succ := by
  apply c.chain.strictly
  exact Fin.succ_pos _

omit [DecidableEq V] in
theorem literal_connector_advance_unique {F : AbstractOrdinalFIFO}
    (c : LiteralConnectorSpec F V) (i j : Fin c.steps)
    (h : c.chain.vertex i.succ=c.chain.vertex j.succ) :
    i=j := Fin.succ_injective _ (c.chain.strictly.injective h)

theorem literal_connector_register_waiting {F : AbstractOrdinalFIFO}
    (c : LiteralConnectorSpec F V) (d : V) (ls : List V)
    (hk : ls.length≤c.anchor) :
    c.register d ls=.waiting := by
  simp only [LiteralConnectorSpec.register,ite_eq_right (not_lt_of_ge hk)]

theorem literal_connector_register_anchor {F : AbstractOrdinalFIFO}
    (c : LiteralConnectorSpec F V) (d : V) (ls : List V) (x : V)
    (hk : c.anchor=ls.length) :
    c.register d (ls++[x])=if c.allowed x then .active c.steps x else .failed := by
  classical
  have he : (ls++[x]).getD c.anchor d=x := by
    rw [hk,List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have hKnown : c.anchor < (ls++[x]).length := by simp [hk]
  have hd : ordinalChainProgress c.chain (ls++[x]).length=0 := by
    unfold ordinalChainProgress
    have hp : ∀ j : Fin c.steps,¬ (c.chain.vertex j.succ < (ls++[x]).length) := by
      intro j hj
      have H := literal_connector_anchor_older_than_advance c j
      rw [hk] at H
      simp only [List.length_append,List.length_singleton] at hj
      omega
    have hf : ((univ : Finset (Fin c.steps)).filter (fun j=>c.chain.vertex j.succ < (ls++[x]).length))=∅ := by
      ext i
      simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      exact hp i
    rw [hf,card_empty]
  have hPos : ordinalChainPosition c.chain (ls++[x]).length=0 := Fin.ext hd
  have hV : (ls++[x]).getD (c.chain.vertex 0) d=x := he
  simp only [LiteralConnectorSpec.register,ite_eq_left hKnown,he,hd,hPos,Nat.sub_zero,hV]

theorem literal_connector_register_active_advance {F : AbstractOrdinalFIFO}
    (c : LiteralConnectorSpec F V) (d : V) (ls : List V) (x : V)
    (i : Fin c.steps) (hi : c.chain.vertex i.succ=ls.length) :
    (c.register d ls=if c.allowed (ls.getD c.anchor d) then
        .active (c.steps-i.val) (ls.getD (c.chain.vertex i.castSucc) d) else .failed) ∧
    (c.register d (ls++[x])=if c.allowed (ls.getD c.anchor d) then
        .active (c.steps-(i.val+1)) x else .failed) := by
  classical
  have hn : c.anchor < ls.length := by rw [←hi]; exact literal_connector_anchor_older_than_advance c i
  have hN : c.anchor < (ls++[x]).length := hn.trans_le (by simp)
  have hAdv : ls.length≤c.chain.vertex i.succ ∧ c.chain.vertex i.succ<(ls++[x]).length := by
    simp [hi]
  have hUnique (j : Fin c.steps)
      (h : ls.length≤c.chain.vertex j.succ ∧ c.chain.vertex j.succ<(ls++[x]).length) : j=i := by
    apply literal_connector_advance_unique c
    simp only [List.length_append,List.length_singleton] at h
    omega
  obtain ⟨hL,hR⟩:=chain_progress_advance_the_selected c.chain ls.length
    (ls++[x]).length i hAdv.1 hAdv.2 hUnique
  have hpL : ordinalChainPosition c.chain ls.length=i.castSucc := Fin.ext hL
  have hpR : ordinalChainPosition c.chain (ls++[x]).length=i.succ := Fin.ext hR
  have hh : (ls++[x]).getD c.anchor d=ls.getD c.anchor d := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hn,←List.getD_eq_getElem?_getD]
  have ht : (ls++[x]).getD (c.chain.vertex i.succ) d=x := by
    rw [hi,List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  constructor
  · simp only [LiteralConnectorSpec.register,ite_eq_left hn,hpL,hL]
  · simp only [LiteralConnectorSpec.register,ite_eq_left hN,hpR,hR,hh,ht]

theorem literal_connector_register_passive {F : AbstractOrdinalFIFO}
    (c : LiteralConnectorSpec F V) (d : V) (ls : List V) (x : V)
    (hAnchor : c.anchor≠ls.length)
    (hNo : ∀ i : Fin c.steps,c.chain.vertex i.succ≠ls.length) :
    c.register d (ls++[x])=c.register d ls := by
  classical
  by_cases hL : c.anchor < ls.length
  · have hR : c.anchor < (ls++[x]).length := hL.trans_le (by simp)
    have hNot (i : Fin c.steps) :
        ¬(ls.length≤c.chain.vertex i.succ ∧ c.chain.vertex i.succ<(ls++[x]).length) := by
      intro h
      apply hNo i
      simp only [List.length_append,List.length_singleton] at h
      omega
    have hEq := chain_progress_unchanged_of_no_new c.chain ls.length (ls++[x]).length (by simp) hNot
    have ha : (ls++[x]).getD c.anchor d=ls.getD c.anchor d := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hL,←List.getD_eq_getElem?_getD]
    have hm := ordinal_chain_position_sticky c.chain ls [x] d ls.length (ls++[x]).length rfl hL hEq
    simp only [LiteralConnectorSpec.register,ite_eq_left hL,ite_eq_left hR,ha,hm,hEq]
  · have hR : (ls++[x]).length≤c.anchor := by
      simp only [List.length_append,List.length_singleton]
      omega
    rw [literal_connector_register_waiting c d ls (Nat.le_of_not_gt hL),
      literal_connector_register_waiting c d (ls++[x]) hR]

#print axioms literal_connector_register_active_advance
end
end JSP960.CriticalQuery.FixedSample

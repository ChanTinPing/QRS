module

public import SATEnergyClauseOwnerWindow
@[expose] public section

/-! Every literal of every clause that the capped assignment can read is
present in the physical finite window (with either orientation). -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge
open SocketQueue

variable {S O : Type} (owner : S → O) (ports : O → List S) (mate : S → S)

theorem ownerWalk_inv_nil {a b : O} {tr : List S} (h : OwnerWalk owner mate a tr b)
    (he : tr=[]) : a=b := by
  cases h with
  | nil => rfl
  | cons x h => cases he

theorem portCovered_mem {d : ℕ} {x : S} {tr : List (S×S)}
    (h : portCovered owner ports mate tr d x) : (x,mate x)∈tr := by
  cases d with
  | zero => exact h
  | succ d => exact h.1

theorem ownerWalk_terminal_ports (hPorts : ∀ s,s∈ports (owner s))
    (inv : Function.Involutive mate) {v w : O} {x : S} {tail : List S}
    (h : OwnerWalk owner mate v (x::tail) w) (hn : NoImmediateReturn mate (x::tail))
    (tr : List (S×S)) (d : ℕ) (hl : tail.length<d)
    (hc : portCovered owner ports mate tr d x) :
    ∀ y∈ports w,(y,mate y)∈tr ∨ (mate y,y)∈tr := by
  induction d generalizing v w x tail with
  | zero => omega
  | succ d ih =>
    have hh := (h.inv_cons owner mate x tail rfl).2
    cases tail with
    | nil =>
      have he : owner (mate x)=w := ownerWalk_inv_nil owner mate hh rfl
      intro y hy
      by_cases hn : y=mate x
      · right
        rw [hn,inv x]
        exact hc.1
      · left
        apply portCovered_mem owner ports mate (d:=d)
        apply hc.2 y
        · rwa [he]
        · exact hn
    | cons z tail =>
      have ho := (hh.inv_cons owner mate z tail rfl).1
      apply ih (v:=owner z) (w:=w) (x:=z) (tail:=tail)
      · exact ho.symm ▸ hh
      · exact hn.2
      · simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hl
      · apply hc.2 z
        · rw [← ho]
          exact hPorts z
        · exact hn.1

variable {V C : Type} (W : RepairClockInput V C)
variable (cOwner : C → O) (vOwner : V → O) (src : C → Fin 3 → S)
variable (hs : ∀ c j,owner (src c j)=cOwner c)
variable (hm : ∀ c,W.active c → ∀ j,owner (mate (src c j))=vOwner (W.port c j).1)
variable (inv : Function.Involutive mate)

include hs hm inv in
theorem clauseBall_all_ports_covered (hPorts : ∀ s,s∈ports (owner s))
    (c : C) (hc : W.active c) (j : Fin 3) (b : ℕ)
    (tr : List (S×S)) (cover : ∀ x∈ports (cOwner c),portCovered owner ports mate tr (2*b+2) x)
    {e : C} (he : e∈W.clauseBall (W.port c j).1 b) :
    ∀ k : Fin 3, (src e k,mate (src e k))∈tr ∨ (mate (src e k),src e k)∈tr := by
  obtain ⟨path,hpath,hl⟩ := clauseBallOwnerWalk W owner mate cOwner vOwner src hs hm inv c hc j b he
  obtain ⟨a,ha,hn,hla⟩ := hpath.compress owner mate inv
  have hlen : a.length≤2*b+2 := hla.trans hl
  intro k
  cases a with
  | nil =>
    have heq : cOwner c=cOwner e := ownerWalk_inv_nil owner mate ha rfl
    left
    apply portCovered_mem owner ports mate (d:=2*b+2)
    apply cover
    rw [heq,← hs e k]
    exact hPorts _
  | cons z tail =>
    have ho := (ha.inv_cons owner mate z tail rfl).1
    have hz : z∈ports (cOwner c) := by rw [← ho]; exact hPorts z
    have hq : (src e k)∈ports (cOwner e) := by rw [← hs e k]; exact hPorts _
    exact ownerWalk_terminal_ports owner ports mate hPorts inv ha hn tr (2*b+2)
      (by simpa only [List.length_cons,Nat.succ_le_iff] using hlen) (cover z hz) _ hq

#print axioms clauseBall_all_ports_covered
end Response.SATModel.EnergyBridge

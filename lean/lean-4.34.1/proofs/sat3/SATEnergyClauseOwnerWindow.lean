module

public import SATEnergySocketOwnerWalk
public import SATEnergyCappedRadius
@[expose] public section

/-! Every clause in the actual capped dependence ball has a short physical
owner walk. This step does not assume that a matched neighbourhood is a tree. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge
open SocketQueue

theorem SocketQueue.OwnerWalk.append {S O : Type} {owner : S → O} {mate : S → S}
    {u v w : O} {a b : List S} (ha : OwnerWalk owner mate u a v) (hb : OwnerWalk owner mate v b w) :
    OwnerWalk owner mate u (a++b) w := by
  induction ha with
  | nil => exact hb
  | cons x h ih => exact .cons x (ih hb)

variable {V C S O : Type} (W : RepairClockInput V C)
variable (owner : S → O) (mate : S → S) (cOwner : C → O) (vOwner : V → O)
variable (src : C → Fin 3 → S)
variable (hs : ∀ c j,owner (src c j)=cOwner c)
variable (hm : ∀ c,W.active c → ∀ j,owner (mate (src c j))=vOwner (W.port c j).1)
variable (inv : Function.Involutive mate)

include hs hm in
theorem forwardClauseOwnerWalk (c : C) (hc : W.active c) (j : Fin 3) :
    OwnerWalk owner mate (cOwner c) [src c j] (vOwner (W.port c j).1) := by
  rw [← hs c j,← hm c hc j]
  exact .cons _ (.nil _)

include hs hm inv in
theorem backwardClauseOwnerWalk (c : C) (hc : W.active c) (j : Fin 3) :
    OwnerWalk owner mate (vOwner (W.port c j).1) [mate (src c j)] (cOwner c) := by
  have h : OwnerWalk owner mate (owner (mate (src c j))) [mate (src c j)]
      (owner (mate (mate (src c j)))) := .cons _ (.nil _)
  rw [inv (src c j),hs c j,hm c hc j] at h
  exact h

include hs hm inv in
theorem nearClauseOwnerWalk {c e : C} (hc : W.active c) (he : W.Near c e) :
    ∃ tr : List S,OwnerWalk owner mate (cOwner c) tr (cOwner e) ∧ tr.length=2 := by
  obtain ⟨he,j,k,hv⟩ := he
  have a := forwardClauseOwnerWalk W owner mate cOwner vOwner src hs hm c hc j
  have b := backwardClauseOwnerWalk W owner mate cOwner vOwner src hs hm inv e he k
  rw [← hv] at b
  exact ⟨_,a.append b,rfl⟩

theorem memClauseBall_active {v : V} {c : C} {b : ℕ} (h : c∈W.clauseBall v b) : W.active c := by
  induction b with
  | zero => exact h.1
  | succ b ih =>
    rcases h with h|⟨e,he,hn⟩
    · exact ih h
    · exact hn.1

include hs hm inv in
theorem clauseBallOwnerWalk (c : C) (hc : W.active c) (j : Fin 3) (b : ℕ)
    {e : C} (he : e∈W.clauseBall (W.port c j).1 b) :
    ∃ tr : List S,OwnerWalk owner mate (cOwner c) tr (cOwner e) ∧ tr.length≤2*b+2 := by
  induction b generalizing e with
  | zero =>
    obtain ⟨he,k,hv⟩ := he
    have a := forwardClauseOwnerWalk W owner mate cOwner vOwner src hs hm c hc j
    have b := backwardClauseOwnerWalk W owner mate cOwner vOwner src hs hm inv e he k
    rw [hv] at b
    exact ⟨_,a.append b,le_rfl⟩
  | succ b ih =>
    rcases he with he|⟨a,ha,hn⟩
    · obtain ⟨tr,htr,hlen⟩ := ih he
      exact ⟨tr,htr,by omega⟩
    · obtain ⟨tr,htr,hlen⟩ := ih ha
      obtain ⟨tr',htr',hlen'⟩ := nearClauseOwnerWalk W owner mate cOwner vOwner src hs hm inv
        (memClauseBall_active W ha) hn
      exact ⟨tr++tr',htr.append htr',by rw [List.length_append,hlen']; omega⟩

#print axioms clauseBallOwnerWalk
end Response.SATModel.EnergyBridge

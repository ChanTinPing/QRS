module

public import SATEnergyStoredFailure
public import SATEnergyNamedLiteralRows
@[expose] public section

/-! A normalized signed-literal packet is sufficient to replay a capped
repair rule, with the same private marks copied into its visit names.
A complete clause means all three ports were recorded, not merely visited. -/
noncomputable section
open scoped Classical
open Finset
namespace Response.SATModel.EnergyBridge
namespace RepairClockInput

variable {V C : Type} [Fintype C] (W : RepairClockInput V C)
variable (P : Finset NamedLiteral) (cv : C → ℕ) (vv : V → ℕ)
variable (seen : C → Fin 3 → Prop)

def packetComplete (P : Finset NamedLiteral) (k : ℕ) : Prop :=
  ∀ j : Fin 3,∃ z : ℕ×Bool,((k,j),z)∈P

def packetClock (P : Finset NamedLiteral) (hard : ℕ → Option Bool)
    (row : ℕ → ℕ → Option Bool×Bool) (fallback : ℕ → Bool) :
    RepairClockInput ℕ ℕ where
  port k j := if h : ∃ z : ℕ×Bool,((k,j),z)∈P then Classical.choose h else (0,false)
  active := packetComplete P
  hard := hard
  row := row
  fallback := fallback

def completeSeen : Finset C := univ.filter (fun c => W.active c ∧ ∀ j,seen c j)

variable (hF : ∀ c j,W.active c → seen c j →
    ((cv c,j),(vv (W.port c j).1,(W.port c j).2))∈P)
variable (hR : ∀ k j z,((k,j),z)∈P →
    ∃ c,cv c=k ∧ seen c j ∧ z=(vv (W.port c j).1,(W.port c j).2))
variable (hc : Set.InjOn cv {c | ∃ j,seen c j})
variable (hAct : ∀ c,(∀ j,seen c j) → W.active c)

include hF hR hc hAct in
theorem packetComplete_iff (k : ℕ) :
    packetComplete P k ↔ ∃ c∈W.completeSeen seen,cv c=k := by
  constructor
  · intro hp
    obtain ⟨z,hz⟩ := hp 0
    obtain ⟨c,he,hs,_⟩ := hR _ _ _ hz
    have hAll (j : Fin 3) : seen c j := by
      obtain ⟨z,hz⟩ := hp j
      obtain ⟨b,he',hs',_⟩ := hR _ _ _ hz
      have h := hc ⟨j,hs'⟩ ⟨0,hs⟩ (he'.trans he.symm)
      exact h ▸ hs'
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,hAct c hAll,hAll⟩,he⟩
  · rintro ⟨c,hm,rfl⟩ j
    exact ⟨_,hF c j (mem_filter.mp hm).2.1 ((mem_filter.mp hm).2.2 j)⟩

include hF hR hc in
theorem packetClock_port (hard : ℕ → Option Bool) (row : ℕ → ℕ → Option Bool×Bool) (fb : ℕ → Bool)
    (c : C) (hm : c∈W.completeSeen seen) (j : Fin 3) :
    (packetClock P hard row fb).port (cv c) j=(vv (W.port c j).1,(W.port c j).2) := by
  obtain ⟨ha,hs⟩ := (mem_filter.mp hm).2
  let h : ∃ z : ℕ×Bool,((cv c,j),z)∈P := ⟨_,hF c j ha (hs j)⟩
  unfold packetClock
  dsimp only
  rw [dite_eq_left h]
  obtain ⟨b,he,hbs,hr⟩ := hR _ _ _ (Classical.choose_spec h)
  have heq := hc ⟨j,hbs⟩ ⟨j,hs j⟩ he
  exact heq ▸ hr

include hF hR hc hAct in
def packetClockView (hard : ℕ → Option Bool) (row : ℕ → ℕ → Option Bool×Bool) (fb : ℕ → Bool)
    (hv : Set.InjOn vv (W.storedVars (W.completeSeen seen) ∅ : Set V))
    (hh : ∀ v∈W.storedVars (W.completeSeen seen) ∅,hard (vv v)=W.hard v)
    (hr : ∀ v∈W.storedVars (W.completeSeen seen) ∅,∀ t,row (vv v) t=W.row v t)
    (hb : ∀ v∈W.storedVars (W.completeSeen seen) ∅,fb (vv v)=W.fallback v) :
    View (W.storedClock (W.completeSeen seen) ∅) (packetClock P hard row fb) where
  vars := ⟨fun v => vv v.val,fun a b e => Subtype.ext (hv a.property b.property e)⟩
  clauses := ⟨fun c => cv c.val,fun a b e =>
    Subtype.ext (hc ⟨0,(mem_filter.mp a.property).2.2 0⟩
       ⟨0,(mem_filter.mp b.property).2.2 0⟩ e)⟩
  ports c j := packetClock_port W P cv vv seen hF hR hc hard row fb c.val c.property j
  active c := by
    change packetComplete P (cv c.val) ↔ W.active c.val
    exact ⟨fun _ => (mem_filter.mp c.property).2.1,fun _ =>
      (packetComplete_iff W P cv vv seen hF hR hc hAct _).mpr ⟨c.val,c.property,rfl⟩⟩
  covers c ha := by
    obtain ⟨z,hz,e⟩ := (packetComplete_iff W P cv vv seen hF hR hc hAct _).mp ha
    exact ⟨⟨z,hz⟩,e⟩
  hard v := hh v.val v.property
  row v t := hr v.val v.property t
  fallback v := hb v.val v.property

#print axioms packetComplete_iff
#print axioms packetClock_port
#print axioms packetClockView
end RepairClockInput
end Response.SATModel.EnergyBridge
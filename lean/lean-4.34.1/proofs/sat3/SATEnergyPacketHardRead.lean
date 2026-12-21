module

public import SATEnergyActualNamedPacketClock
@[expose] public section

/-! A canonical packet's hard marks use its physical variable-side
words. If more than one true port references that variable, its putative
duplicate marks agree before any averaging. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge

def namedHardOf {X : Type} {u p : ℕ} (v : Inventory p u) (hard : X → Fin p → Option Bool)
    (z : ℕ × SideMark X u) : Option (ℕ×Option Bool) :=
  if z.2.1 then some (z.1,hard z.2.2.1 (v (finProdFinEquiv.symm z.2.2.2)).1) else none

def packetHardRecords {X : Type} {u p : ℕ} (v : Inventory p u) (hard : X → Fin p → Option Bool)
    (edges : List (NamedMarkEdge X u)) : Finset (ℕ×Option Bool) :=
  ((edges.flatMap (fun e => [e.1,e.2])).filterMap (namedHardOf v hard)).toFinset

def packetHard {X : Type} {u p : ℕ} (v : Inventory p u) (hard : X → Fin p → Option Bool)
    (edges : List (NamedMarkEdge X u)) (k : ℕ) : Option Bool :=
  if h : ∃ w,(k,w)∈packetHardRecords v hard edges then Classical.choose h else none

theorem packetHardRecords_physical {X : Type} {n u p : ℕ} (v : Inventory p u)
    (hard : X → Fin p → Option Bool) (tape : Fin n → X)
    (tr : List (MacroSocket n u×MacroSocket n u)) (names : List (MacroOwner n u p))
    (k : ℕ) (w : Option Bool) :
    (k,w) ∈ packetHardRecords v hard (tr.map (namedPhysicalEdge v tape names)) ↔
      ∃ b : Fin n×Fin (u*3), (∃ e∈tr,e.1=Sum.inr b ∨ e.2=Sum.inr b) ∧
        k=visitNumber names (macroOwnerOf v (Sum.inr b)) ∧
        w=hard (tape b.1) (v (finProdFinEquiv.symm b.2)).1 := by
  let a := fun s : MacroSocket n u => (visitNumber names (macroOwnerOf v s),sideMark tape s)
  constructor
  · intro h
    obtain ⟨z,hz,hs⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp h)
    obtain ⟨e,he,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    have hz' : z=a f.1 ∨ z=a f.2 := by
      simpa only [namedPhysicalEdge,List.mem_cons,List.not_mem_nil,or_false] using hz
    obtain ⟨s,hsf,he⟩ : ∃ s : MacroSocket n u,(f.1=s ∨ f.2=s) ∧ z=a s := by
      rcases hz' with h|h
      · exact ⟨_,Or.inl rfl,h⟩
      · exact ⟨_,Or.inr rfl,h⟩
    rw [he] at hs
    cases s with
    | inl b => change (none : Option (ℕ×Option Bool))=some (k,w) at hs; contradiction
    | inr b =>
      have he' := Option.some.inj hs
      exact ⟨b,⟨f,hf,hsf⟩,(congrArg Prod.fst he').symm,(congrArg Prod.snd he').symm⟩
  · rintro ⟨b,⟨e,he,h⟩,rfl,rfl⟩
    apply List.mem_toFinset.mpr
    refine List.mem_filterMap.mpr ⟨a (Sum.inr b),?_,rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨namedPhysicalEdge v tape names e,List.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
    rcases h with h|h
    · exact List.mem_cons.mpr (Or.inl (congrArg a h).symm)
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (congrArg a h).symm)))

theorem packetHard_physical {X : Type} {n u p : ℕ} (v : Inventory p u)
    (hard : X → Fin p → Option Bool) (tape : Fin n → X)
    (tr : List (MacroSocket n u×MacroSocket n u)) (names : List (MacroOwner n u p))
    (hNames : ∀ e∈tr,macroOwnerOf v e.1∈names ∧ macroOwnerOf v e.2∈names)
    (b : Fin n×Fin (u*3)) (hb : ∃ e∈tr,e.1=Sum.inr b ∨ e.2=Sum.inr b) :
    packetHard v hard (tr.map (namedPhysicalEdge v tape names))
      (visitNumber names (macroOwnerOf v (Sum.inr b))) =
      hard (tape b.1) (v (finProdFinEquiv.symm b.2)).1 := by
  let k := visitNumber names (macroOwnerOf v (Sum.inr b))
  let P := packetHardRecords v hard (tr.map (namedPhysicalEdge v tape names))
  let hz : ∃ w,(k,w)∈P :=
    ⟨_,(packetHardRecords_physical v hard tape tr names k _).mpr ⟨b,hb,rfl,rfl⟩⟩
  unfold packetHard
  rw [dite_eq_left hz]
  obtain ⟨b',hb',he,hh⟩ :=
    (packetHardRecords_physical v hard tape tr names _ _).mp (Classical.choose_spec hz)
  have hN (z : Fin n×Fin (u*3)) (h : ∃ e∈tr,e.1=Sum.inr z ∨ e.2=Sum.inr z) :
      macroOwnerOf v (Sum.inr z)∈names := by
    obtain ⟨e,he,ha|ha⟩ := h
    · rw [← ha]; exact (hNames e he).1
    · rw [← ha]; exact (hNames e he).2
  have ho := visitNumber_inj_on names (hN b hb) (hN b' hb') he
  exact hh.trans (actualRightSocket_word_hard_same_owner v tape b b' ho hard).symm

#print axioms packetHardRecords_physical
#print axioms packetHard_physical
end Response.SATModel.EnergyBridge
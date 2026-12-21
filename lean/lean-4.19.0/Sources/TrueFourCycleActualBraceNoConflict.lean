module

public import TrueFourCycleActualBraceReadProjection
public import TrueFourCycleCoreCoverBudget
@[expose] public section

/-! A cleaned, declared-core branch of the actual marked brace now
satisfies the precise no-conflict event in the signed transfer.
This is the connection between the true six-sweep trace and the iid
private tape; effective-core projection is a further comparison. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline FirstRead PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {O C R : Type*} {g : Graph} {os : List Offer}

theorem actual_owned_brace_clean_firstRead
    (P : Presentation O C g os) (offers : Finset Offer)
    {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S) (kind : O → Fin d)
    (hKind : ∀ o, (label (kind o)).val = P.kind o)
    (resources : R ↪ Edge) (owner : O → R)
    (hOwner : ∀ c o, o ∈ P.catalog c → resources (owner o) ∈ (P.data c).focus ∧
      resources (owner o) ∈ faceEdges (P.kind o))
    (core : Finset (Fin d)) (i : Fin d) (x : RawTwoTape d)
    (a b c : C) (t₁ t₂ t₃ : ℝ) (k : ℕ) (seen : Finset ℕ)
    (ha : coversFocus seen (P.data a).focus) (hb : coversFocus seen (P.data b).focus)
    (hc : coversFocus seen (P.data c).focus)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (seed : Finset Edge) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true) (hOff : ∀ T ∈ os, T ∈ offers)
    (haS : (P.data a).focus ⊆ seed) (hbS : (P.data b).focus ⊆ seed)
    (hcS : (P.data c).focus ⊆ seed) :
    let hC := (actual_brace_trace_chronological_causal P label i x a b c
      t₁ t₂ t₃ seen k ha hb hc).1
    let L := hC.birthLog P hHost hCanon hSeed
    let K := (L.asResourceForest.retain (L.repairMarks offers) ∪ seed) ∪ L.extra
    let lab : Fin d ↪ Offer := ⟨fun j => (label j).val,Subtype.val_injective.comp label.injective⟩
    (∀ T ∈ os, ∀ e ∈ faceEdges T, ∀ f ∈ faceEdges T,
      e ∈ K → f ∈ K → e ≠ f → T ∈ core.map lab) →
    NoConflict physicalOfOwned
      ((ownedActivePassiveBits kind owner core i (scanner (P.catalog ∘ P.next) k t₁ (P.catalog a))
        (scanner (P.catalog ∘ P.next) k t₂ (P.catalog b))
        (scanner (P.catalog ∘ P.next) k t₃ (P.catalog c))).run
        (x ∘ physicalOfOwned)).1 := by
  dsimp only
  let F := scanner (P.catalog ∘ P.next) k t₁ (P.catalog a)
  let G := scanner (P.catalog ∘ P.next) k t₂ (P.catalog b)
  let H := scanner (P.catalog ∘ P.next) k t₃ (P.catalog c)
  let q := ((compiledActivePassiveBits kind i F G H).run (x ∘ rawKey kind)).1
  let hx := actual_brace_trace_chronological_causal P label i x a b c t₁ t₂ t₃ seen k ha hb hc
  let lab : Fin d ↪ Offer := ⟨fun j => (label j).val,Subtype.val_injective.comp label.injective⟩
  intro hCover
  rw [ownedActivePassiveBits_run_physical]
  refine actual_owned_readout_noConflict P offers hx.1 _ hx.2 hHost hCanon seed hSeed
    hEnabled hOff ?_ lab resources kind owner core q hKind ?_ hCover
  · intro z hz
    change z = a ∨ z = b ∨ z = c at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  · intro o ho
    have hm := List.mem_map_of_mem (f := Prod.fst) ho
    have hProj := actual_mixed_brace_trace_exact_read_projection P label kind hKind
      i x a b c t₁ t₂ t₃ k
    change q.map Prod.fst = _ at hProj
    rw [hProj] at hm
    obtain ⟨z,hZ⟩ := mem_reads_iff.mp hm
    have hCat := (hx.1.read_focus_known_at_end P hZ).1
    exact ⟨z,hZ,hOwner z o.1 hCat⟩

end
end JSP960.TrueFourCycle


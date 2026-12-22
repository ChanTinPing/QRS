module


public import BookSingleSurvivalFixedGate
public import BookSingleSurvivalRareCover
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival
open Catalog Eager Replay Visits PathLayout SeedOrigin Chronological CanonicalDefect ActualSpines
open CodeEvent ShortCodeHit HostFreeShape ConcreteBlocks FirstKeep BlockAssembly FixedGate
open scoped List ENNReal BigOperators
universe u
noncomputable section
variable {Root : Type u} [Fintype Root] [DecidableEq Root] {g : Graph} {os : List Offer} {L : Nat}
variable {v₀ n : Nat}
local instance : DecidableEq Offer := Classical.decEq _

omit [Fintype Root] [DecidableEq Root] in
def t4IndexPair (r s : Root) (i : Fin 4) : Root := if i.val=0 then r else s

set_option maxHeartbeats 600000 in
theorem t4_general_seed_pair_cover
    (hinit : ∀ T∈os, Eligible g T)
    (focus : Root → Finset (HostEdge g)) (f : Root → Edge)
    (hF : ∀ r,physicalFocus (focus r)={f r}) (hf : Function.Injective f)
    (r s : Root) (hrs : r≠s)
    (fuel d : ℕ) (hCap : fuel≤L+1) (t : ℝ)
    (get : ∀ i : Owner Root os, TapeAt (g:=g) (L:=L) i)
    (hUnit : get ∈ LongBin.unitTapes)
    (seed : Finset Edge) (U : Finset Nat)
    (hSeed : seed⊆g.toFinset) (hCan : ∀ e∈seed,e.1<e.2)
    (hKnown : ∀ e∈seed,e.1∈U ∧ e.2∈U) (hFree : ∀ T : Offer,¬faceEdges T⊆seed)
    (hInR : f r∈seed) (hInS : f s∈seed)
    (uLabels : Fin v₀→Nat) (hU : U=Finset.univ.image uLabels)
    (hVert : ∀ T∈os,∀ x∈faceVerts T,x<n)
    (hFail : ¬ NoConflict (fun o : Address Root g os L=>o.2.1)
      (words (trace (rootCall r (focus r)) (rootCall s (focus s)) fuel t t (flatten firstBlock get)))) :
    get ∈ LongBin.deepUnrestricted r focus fuel t d ∨
    get ∈ LongBin.deepUnrestricted s focus fuel t d ∨
    (∃ x∈U,∃ y∈U,x≠y ∧ edge x y∈g.toFinset ∧ edge x y∉seed) ∨
    ∃ (a b c : Fin d) (code : Code n v₀ a.1 b.1 c.1),
      get∈guardedEvent code (fun i=>{f (t4IndexPair r s i)}) seed uLabels (t4IndexPair r s)
        focus fuel d hCap t := by
  classical
  let rs := t4IndexPair r s
  let R : Call Root g os L := rootCall r (focus r)
  let S : Call Root g os L := rootCall s (focus s)
  let owner : Edge→Call Root g os L := fun e=>if e=f r then R else S
  have hR : R=rootCall (rs 0) (focus (rs 0)) := by simp [R,rs,t4IndexPair]
  have hS : S=rootCall (rs 1) (focus (rs 1)) := by simp [S,rs,t4IndexPair]
  have hRF : (physicalCall R).focus={f r} := hF r
  have hSF : (physicalCall S).focus={f s} := hF s
  have hRegR : SeedAndAncestors.Regular (physicalCall R) :=
    Or.inl ⟨rfl,by rw [hRF,Finset.card_singleton]⟩
  have hRegS : SeedAndAncestors.Regular (physicalCall S) :=
    Or.inl ⟨rfl,by rw [hSF,Finset.card_singleton]⟩
  have hOwnR : ∀ e∈(physicalCall R).focus,e∈seed ∧ owner e=R := by
    intro e he
    rw [hRF,Finset.mem_singleton] at he
    subst e
    exact ⟨hInR,ite_eq_left rfl⟩
  have hOwnS : ∀ e∈(physicalCall S).focus,e∈seed ∧ owner e=S := by
    intro e he
    rw [hSF,Finset.mem_singleton] at he
    subst e
    exact ⟨hInS, ite_eq_right (fun he=>hrs (hf he.symm))⟩
  have h := actual_pair_cover hinit rs focus (fun i=>{f (rs i)}) (fun i=>hF (rs i))
    0 1 R S hR hS hRegR hRegS hrs fuel hCap t get hUnit seed U hSeed hCan hKnown hFree owner
    hOwnR hOwnS d uLabels hU hVert hFail
  have hr0 : rs 0 = r := by simp [rs,t4IndexPair]
  have hs1 : rs 1 = s := by simp [rs,t4IndexPair]
  rw [hr0,hs1] at h
  exact h


omit [Fintype Root] [DecidableEq Root] in
theorem t4_choose_conflict_roots
    (tags : List Root) (hComp : ∀ r∈tags,∃ s∈tags,r≠s)
    (focus : Root → Finset (HostEdge g))
    (fuel : ℕ) (t : ℝ) (get : Address Root g os L → ℝ)
    (hFail : ¬NoConflict (fun o : Address Root g os L=>o.2.1)
      ((book (fun o=>Catalog.catalog (nextCall o)) fuel (rootInput tags focus t)).run get).1) :
    ∃ r∈tags,∃ s∈tags,r≠s ∧
      ¬NoConflict (fun o : Address Root g os L=>o.2.1)
        (words (trace (rootCall r (focus r)) (rootCall s (focus s)) fuel t t get)) := by
  obtain ⟨r,hr,s,hs,hPair⟩ := RareCover.book_conflict_root_subset tags focus t fuel get hFail
  rcases hPair with ⟨rfl,hSingle⟩|⟨hne,hBad⟩
  · obtain ⟨s,hs,hne⟩ := hComp r hr
    refine ⟨r,hr,s,hs,hne,?_⟩
    intro h
    apply hSingle
    intro x hx y hy he
    exact h x (by change x ∈ words (_++_); rw [words_append]; exact List.mem_append_left _ hx)
      y (by change y ∈ words (_++_); rw [words_append]; exact List.mem_append_left _ hy) he
  · exact ⟨r,hr,s,hs,hne,hBad⟩

end
end JSP960.BookPrivateCavity.SameM


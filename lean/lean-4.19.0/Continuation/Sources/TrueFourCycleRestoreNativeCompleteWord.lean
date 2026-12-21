module

public import TrueFourCycleRestoreCompleteWord
public import TrueFourCycleRestoreLiteralJobs
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.PhysicalInvocation
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture
noncomputable section

def restoreRootSlots {g : Graph} {os : List Offer} {J : ℕ}
    (edges : Fin J ↪ HostEdge g) (B : ℕ) : List (Call (Fin J) g os B) :=
  List.ofFn (restoreRoot edges B)

theorem restore_mixedTrace_map_eq_completeWord {Root : Type*} {g : Graph} {os : List Offer}
    {B : ℕ} (hinit : ∀ T∈os,Eligible g T)
    (get : Address Root g os B→ℝ) (K : ℕ) (t : ℝ) (cs : List (Call Root g os B)) :
    mixedTrace (actualPresentation Root g os B hinit) K (cs.map (fun r=>⟨get,r,t⟩)) =
      restoreCompleteWord get catalog nextCall K t cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (timed get catalog nextCall K c t).1 ++
      mixedTrace (actualPresentation Root g os B hinit) K (cs.map (fun r=>⟨get,r,t⟩)) = _
    rw [ih]
    rfl

theorem restore_roster_word_eq_paid_word {g : Graph} {os : List Offer}
    {J : ℕ} (edges : Fin J ↪ HostEdge g) (B K : ℕ) (x : OfferType os × Fin 1 → ℝ)
    (hinit : ∀ T∈os,Eligible g T) :
    mixedTrace (actualPresentation (Fin J) g os B hinit) K (restoreRimJobs edges B x) =
      restoreCompleteWord (fun o=>rawReplicaPriority os x (fun _=>0) o.2.val)
        catalog nextCall K 1 (restoreRootSlots edges B) := by
  rw [←restore_mixedTrace_map_eq_completeWord hinit]
  congr 1
  unfold restoreRootSlots restoreRimJobs
  rw [List.map_ofFn]
  rfl

/-- The level-one excess event in the priced witness is exactly the one that
    controls a collision in the all-horizon native decoder. Independent
    root tags are literal, but their physical singleton resources are distinct. -/
theorem restore_actual_declared_clean_noConflict {n : ℕ} (a b c d : Fin n)
    (all : Finset Offer) (g : Graph) {J : ℕ} (edges : Fin J ↪ HostEdge g)
    (hEdge : ∀ i,(edges i).val∈restoreRimSeed g a b c d)
    (B K : ℕ) (hK : K≤B) (hCanon : ∀ e∈g.toFinset,e.1<e.2) :
    let os := restoreExterior (nativeRimInternal a b c d) (suffixCatalog all g)
    let hinit : ∀ T∈os,Eligible g T := fun T hT =>
      c4_suffix_catalog_eligible all g T ((restore_mem_exterior _ _ _).mp hT).1
    let P := actualPresentation (Fin J) g os B hinit
    ∀ x : OfferType os × Fin 1 → ℝ,
      let get := fun o : Address (Fin J) g os B=>rawReplicaPriority os x (fun _=>0) o.2.val
      extraSnapshot P (restoreRimSeed g a b c d) (restoreRimVertices a b c d)
        (mixedTrace P K (restoreRimJobs edges B x))=∅ →
      NoConflict (fun o : Address (Fin J) g os B=>o.2.val)
        ((restoreAllScanners (catalog ∘ nextCall) K 1 ((restoreRootSlots edges B).map catalog)).run get).1 := by
  classical
  intro os hinit P x get hClean
  let cs := restoreRootSlots (os:=os) edges B
  let seed := restoreRimSeed g a b c d
  let seen := restoreRimVertices a b c d
  have hS : seed⊆JSP960.BookJointSurvival.within seen g.toFinset := Finset.Subset.rfl
  have hEnable (T : Offer) (hT : T∈os) : enabled seed T=true :=
    restore_exterior_enabled a b c d g T ((restore_mem_exterior _ _ _).mp hT).2
  have hDistinct : (cs.map Call.root).Nodup := by
    unfold cs restoreRootSlots
    rw [List.map_ofFn]
    exact List.nodup_ofFn.mpr (fun _ _ h=>h)
  have hDepth (r : Call (Fin J) g os B) (hr : r∈cs) : K+r.history.back.length≤B+1 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    change K+0≤B+1
    omega
  have hFocus (r : Call (Fin J) g os B) (hr : r∈cs) :
      coversFocus seen (physicalCall r).focus := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    rw [restore_rim_root_focus]
    intro e he
    obtain rfl := mem_singleton.mp he
    have hI := hS (hEdge i)
    exact (mem_filter.mp hI).2
  have hDis (r : Call (Fin J) g os B) (hr : r∈cs)
      (s : Call (Fin J) g os B) (hs : s∈cs) (hne : r≠s) :
      Disjoint (physicalCall r).focus (physicalCall s).focus := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hs
    rw [restore_rim_root_focus,restore_rim_root_focus]
    apply Finset.disjoint_left.mpr
    intro e hi hj
    have h := (mem_singleton.mp hi).symm.trans (mem_singleton.mp hj)
    have hEq := edges.injective (Subtype.ext h)
    exact hne (congrArg (restoreRoot (os:=os) edges B) hEq)
  have h0 := restore_roster_word_eq_paid_word edges B K x hinit
  dsimp only [P] at hClean
  rw [h0] at hClean
  exact restore_native_completeWord_noConflict hinit get K 1 cs seed seen hCanon hS hEnable
    hDistinct hDepth hFocus hDis hClean

end
end JSP960.TrueFourCycle

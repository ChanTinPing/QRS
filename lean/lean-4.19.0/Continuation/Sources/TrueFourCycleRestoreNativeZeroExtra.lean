module

public import TrueFourCycleRestoreCleanForcedLeaf
public import TrueFourCycleNaturalMeanDecomposition
public import TrueFourCycleNativeTetraNamedSeed
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.ChronologicalScan
open JSP960.BookSingleSurvival.Actual JSP960.RemovalProcess JSP960.TerminalInvariants
noncomputable section

def restoreRimVertices {n : ℕ} (a b c d : Fin n) : Finset ℕ := {a.val,b.val,c.val,d.val}

def restoreRimSeed {n : ℕ} (g : Graph) (a b c d : Fin n) : Finset Edge :=
  JSP960.BookJointSurvival.within (restoreRimVertices a b c d) g.toFinset

theorem restore_internal_verts_subset {n : ℕ} (a b c d : Fin n) (T : Offer)
    (h : nativeRimInternal a b c d T=true) :
    faceVerts T⊆restoreRimVertices a b c d := by
  exact of_decide_eq_true h

/-- A literal exterior face has at most one edge in the full induced rim seed.
    Unlike a rim-only seed this includes any actually present diagonal. -/
theorem restore_exterior_enabled {n : ℕ} (a b c d : Fin n) (g : Graph) (T : Offer)
    (h : nativeRimInternal a b c d T=false) : enabled (restoreRimSeed g a b c d) T=true := by
  classical
  apply decide_eq_true
  by_contra hNot
  have hTwo : 1 < (faceEdges T ∩ restoreRimSeed g a b c d).card := by omega
  obtain ⟨e,he,f,hf,hNe⟩ := Finset.one_lt_card.mp hTwo
  have heS := (mem_inter.mp he).2
  have hfS := (mem_inter.mp hf).2
  unfold restoreRimSeed JSP960.BookJointSurvival.within at heS hfS
  obtain ⟨he1,he2⟩ := (mem_filter.mp heS).2
  obtain ⟨hf1,hf2⟩ := (mem_filter.mp hfS).2
  have hV : faceVerts T⊆restoreRimVertices a b c d := by
    rw [two_distinct_face_edges_cover_vertices (mem_inter.mp he).1 (mem_inter.mp hf).1 hNe]
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    exacts [he1,he2,hf1,hf2]
  have hB : nativeRimInternal a b c d T=true := decide_eq_true hV
  rw [h] at hB
  contradiction

section
variable {O C V : Type*} [LinearOrder V]

set_option maxHeartbeats 850000 in
/-- Zero induced excess on a literal OFF word supplies its force immunity without
    an extra freshness hypothesis. Acceptances and queries are on the same ON tape. -/
theorem restore_native_zero_extra_leaf {n : ℕ} (a b c d : Fin n)
    (g : Graph) (hg : g.Nodup) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (L : List Offer) (P : Presentation O C g (restoreExterior (nativeRimInternal a b c d) L))
    (hHost : ∀ T ∈ restoreExterior (nativeRimInternal a b c d) L, faceEdges T⊆g.toFinset)
    (prio : Offer→V) (hs : L.Pairwise (fun U T=>prio U<prio T))
    (word : List (Action C O)) (roots : Set C)
    (hc : Chronology P (restoreRimVertices a b c d) word)
    (hCausal : Causal P.next (roots,∅) word)
    (hInj : ∀ x o p,o∈P.catalog x → p∈P.catalog x → P.kind o=P.kind p → o=p)
    (hRoots : ∀ x∈roots,coversFocus (restoreRimVertices a b c d) (P.data x).focus)
    (hDis : ∀ x∈roots,∀ y∈roots,x≠y → Disjoint (P.data x).focus (P.data y).focus)
    (hZero : extraSnapshot P (restoreRimSeed g a b c d) (restoreRimVertices a b c d) word=∅)
    (hLog : word.Nodup) (j : ℕ) (r : C) (t : V)
    (hWord : (timed (prio ∘ P.kind) P.catalog P.next j r t).1⊆word)
    (hNo : ¬RawReach (prio ∘ P.kind) P.catalog P.next j r t)
    (hPar : ∀ T,(P.data r).parent=some T → prio T=t) :
    focusAlive g L prio (P.data r).focus t ↔
      restoreForceSafe (nativeRimInternal a b c d) g L prio (P.data r).focus t ∧
      focusAlive g (restoreExterior (nativeRimInternal a b c d) L) prio (P.data r).focus t := by
  let seed := restoreRimSeed g a b c d
  let seen := restoreRimVertices a b c d
  have hSub : seed⊆JSP960.BookJointSurvival.within seen g.toFinset := Finset.Subset.rfl
  have hEnabled (x : C) (o : O) (ho : o∈P.catalog x) :
      enabled seed (P.kind o)=true :=
    restore_exterior_enabled a b c d g (P.kind o)
      ((restore_mem_exterior _ _ _).mp (P.sound x o ho).1).2
  have hRead := zero_extra_physical_reads_unique P hHost hc hCausal hCanon hSub hEnabled
    hInj hRoots hDis hZero hLog
  have hFresh := fresh_of_unique_reads P hHost hc hCausal hCanon hSub hEnabled hZero hLog hRead
  exact restore_clean_forced_leaf (nativeRimInternal a b c d) P hg
    (fun e he=>hCanon e (List.mem_toFinset.mpr he)) prio hs seen word hc hFresh
    (fun T _ hT=>restore_internal_verts_subset a b c d T hT) j r t hWord hNo hPar

end
end
end JSP960.TrueFourCycle

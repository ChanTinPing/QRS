module

public import TrueFourCycleNativeOwnedSupportLedger
public import TrueFourCycleNativeConeOwnerOrientation
public import TrueFourCycleCoreSignedPartition
@[expose] public section

/-! A raw physical mark has at most one appropriately oriented clean
declared core on its canonical old tape. The declaration does not
condition on clock events beyond the physical action history. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped BigOperators
noncomputable section

inductive OwnedMarkedCore
  | cone (v L : ℕ) (xs : Fin (L+1)↪ℕ)
  | tetra (x : ℕ)

def OwnedMarkedCore.support (T : Offer) : OwnedMarkedCore→Finset ℕ
  | .cone v _ xs => conePathVertices v xs
  | .tetra x => insert x (faceVerts T)

def OwnedMarkedCore.valid (T : Offer) (g : Graph) (first : Edge) : OwnedMarkedCore→Prop
  | .cone v L xs =>
    3≤L ∧ (∀ i,v≠xs i) ∧ faceVerts T={v,xs 0,xs (Fin.last L)} ∧
      faceEdges T=conePathSeed v xs ∧
      within (conePathVertices v xs) g.toFinset=conePathCore v xs ∧
      first=coneSpoke v xs 0 ∧
      (∃ τ : Fin L→Offer,∀ j,faceVerts (τ j)={v,xs j.castSucc,xs j.succ})
  | .tetra x =>
    x∉faceVerts T ∧ within (insert x (faceVerts T)) g.toFinset=tetraNamedSeed (insert x (faceVerts T))

theorem OwnedMarkedCore.seed_subset {T : Offer} {g : Graph} {first : Edge} {F : OwnedMarkedCore}
    (h : F.valid T g first) : faceVerts T⊆F.support T := by
  cases F with
  | tetra x => exact fun _ hz=>Finset.mem_insert_of_mem hz
  | cone v L xs =>
    rcases h with ⟨_,_,hVert,_,_,_,_⟩
    rw [hVert]
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨Fin.last L,Finset.mem_univ _,rfl⟩)

theorem OwnedMarkedCore.size_identity {T : Offer} {g : Graph} {first : Edge} {F : OwnedMarkedCore}
    (h : F.valid T g first) : (within (F.support T) g.toFinset).card+2=2*(F.support T).card := by
  cases F with
  | cone v L xs =>
    rcases h with ⟨hL,hV,_,_,hA,_,_⟩
    simp only [OwnedMarkedCore.support,hA,conePathCore_card v xs hV (by omega),
      conePathVertices_card v xs hV]
    omega
  | tetra x =>
    rcases h with ⟨hx,hA⟩
    have hS : (insert x (faceVerts T)).card=4 := by
      rw [Finset.card_insert_of_not_mem hx,faceVerts_card]
    simp only [OwnedMarkedCore.support,hA,hS]
    rw [tetraNamedSeed_card _ hS]

set_option maxHeartbeats 14000000 in
theorem OwnedMarkedCore.support_injective_on_valid
    {T : Offer} {g : Graph} {first : Edge}
    {F J : OwnedMarkedCore} (hF : F.valid T g first) (hJ : J.valid T g first)
    (hS : F.support T=J.support T) : F=J := by
  cases F with
  | tetra x =>
    rcases hF with ⟨hx,hCore⟩
    cases J with
    | tetra y =>
      change insert x (faceVerts T)=insert y (faceVerts T) at hS
      have hx' : x∈insert y (faceVerts T) := hS ▸ Finset.mem_insert_self _ _
      have hy := (Finset.mem_insert.mp hx').resolve_right hx
      rw [hy]
    | cone v L xs =>
      rcases hJ with ⟨hL,hV,_,_,_,_,_⟩
      have hc := congrArg Finset.card hS
      change (insert x (faceVerts T)).card=(conePathVertices v xs).card at hc
      rw [Finset.card_insert_of_not_mem hx,faceVerts_card,conePathVertices_card v xs hV] at hc
      omega
  | cone v L xs =>
    rcases hF with ⟨hL,hV,_,hSeed,hCore,hFirst,τ,ht⟩
    cases J with
    | tetra y =>
      rcases hJ with ⟨hy,_⟩
      have hc := congrArg Finset.card hS
      change (conePathVertices v xs).card=(insert y (faceVerts T)).card at hc
      rw [Finset.card_insert_of_not_mem hy,faceVerts_card,conePathVertices_card v xs hV] at hc
      omega
    | cone w M ys =>
      rcases hJ with ⟨hM,hW,_,hSeed',hCore',hFirst',_,_⟩
      change conePathVertices v xs=conePathVertices w ys at hS
      have hG : conePathCore v xs=conePathCore w ys :=
        hCore.symm.trans ((congrArg (fun S=>within S g.toFinset) hS).trans hCore')
      obtain ⟨rfl,rfl,h⟩ := clean_open_owner_orientation_unique v w xs ys hL hM hV hW
        hS hG (hSeed.symm.trans hSeed') (hFirst.symm.trans hFirst') τ ht
      rw [eq_of_heq h]

variable {O C : Type*} {g : Graph} {os : List Offer}

def OwnedMarkedCore.owns (F : OwnedMarkedCore) (T : Offer) (first : Edge)
    (P : Presentation O C g os) (full : List (Action C O)) : Prop :=
  let S := F.support T
  F.valid T g first ∧ S⊆advance P (faceVerts T) full ∧
    extraSnapshot P (within S g.toFinset) S full=∅

set_option maxHeartbeats 14000000 in
theorem owned_marked_core_old_ledger
    {T : Offer} {first : Edge} {F : OwnedMarkedCore}
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    {full : List (Action C O)} (hCh : Chronology P (faceVerts T) full)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    (h : F.owns T first P full) :
    let A := hCh.birthLog P hHost hCanon hSeed
    ∃ e,A.extra={e} ∧ IsActualExtraParentHull A e (F.support T) := by
  classical
  intro A
  obtain ⟨hV,hN,hC⟩ := h
  obtain ⟨e,he,hE,hPar⟩ := known_clean_preplant_has_one_closed_original_extra P hHost
    hCh hCanon hSeed (OwnedMarkedCore.seed_subset (T:=T) (g:=g) (first:=first) (F:=F) hV)
    hN (OwnedMarkedCore.size_identity (T:=T) (g:=g) (first:=first) (F:=F) hV) hC
  refine ⟨e,he,?_⟩
  cases F with
  | tetra x =>
    exact known_tetra_extra_parent_hull A T x e rfl rfl (he.symm ▸ Finset.mem_singleton_self _) hE hPar
  | cone v L xs =>
    rcases hV with ⟨hL,hv,hI,hS,hW,_,_⟩
    have hWith : within (conePathVertices v xs) A.host=conePathCore v xs := hW
    change e∈within (conePathVertices v xs) A.host at hE
    rw [hWith] at hE
    have hN' : conePathVertices v xs⊆A.enrolled := by
      rw [hCh.birthLog_enrolled P hHost hCanon hSeed]
      exact hN
    exact known_closed_long_cone_extra_parent_hull A v xs hv hL hI hS hWith hN' hPar he hE

theorem owned_marked_core_unique
    {T : Offer} {first : Edge} {F J : OwnedMarkedCore}
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    {full : List (Action C O)} (hCh : Chronology P (faceVerts T) full)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    (hF : F.owns T first P full) (hJ : J.owns T first P full) : F=J := by
  obtain ⟨e,he,hE⟩ := owned_marked_core_old_ledger P hHost hCh hCanon hSeed hF
  obtain ⟨f,hf,hF'⟩ := owned_marked_core_old_ledger P hHost hCh hCanon hSeed hJ
  exact OwnedMarkedCore.support_injective_on_valid hF.1 hJ.1
    (known_actual_core_support_unique _ he hf hE hF')

/-- Signed original low-excess marks are partitioned by the physical
clean frames, assuming the finite chosen family retains every selected
forward frame. The one-extra count and no-duplicate conditions are
proved by the old ledger; they are not separate probabilistic inputs. -/
theorem actual_low_extra_signed_partition
    {I X : Type*} (M : Finset I) (Cores : Finset OwnedMarkedCore)
    {T : Offer} (first : Edge)
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    (trace : I→X→List (Action C O)) (mark : I→X→ℝ)
    (hCh : ∀ i∈M,∀ x,Chronology P (faceVerts T) (trace i x))
    (hForward : ∀ i∈M,∀ x,mark i x≠0 →
      (extraSnapshot P (faceEdges T) (faceVerts T) (trace i x)).card≤1 →
      ∃ F∈Cores,F.owns T first P (trace i x))
    (x : X) :
    (∑ F∈Cores,∑ i∈M,signedEventCut (F.owns T first P (trace i x)) (mark i x)) =
      ∑ i∈M,signedEventCut ((extraSnapshot P (faceEdges T) (faceVerts T) (trace i x)).card≤1) (mark i x) := by
  refine signed_core_partition_exact_on_trace M Cores mark _ _ hForward ?_ ?_ x
  · intro i hi x F _ _ hx
    obtain ⟨e,he,_⟩ := owned_marked_core_old_ledger P hHost (hCh i hi x) hCanon hSeed hx
    rw [(hCh i hi x).extraSnapshot_eq P hHost hCanon hSeed,he,Finset.card_singleton]
  · intro i hi x F _ J _ _ hF hJ
    exact owned_marked_core_unique P hHost (hCh i hi x) hCanon hSeed hF hJ

end
end JSP960.TrueFourCycle

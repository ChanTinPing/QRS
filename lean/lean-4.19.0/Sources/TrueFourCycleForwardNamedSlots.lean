module

public import TrueFourCycleForwardTrimFamily
public import BookJointSurvivalWindowMass
public import BookSingleSurvivalOffPathTiming
@[expose] public section

/-! The entire sorted clean forward skeleton pays one real-time ordered
simplex. Each off-core physical coordinate is the actual complement of
the pinned birth types, and each decoded pair assay uses the same depth
and threshold as in the original untrimmed chronology. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def forwardNamedBan {m : ℕ} {os : List Offer} (key : Fin m ↪ OfferType os) : Finset Offer :=
  Finset.univ.image (fun i => (key i).val)

def forwardSinglePacket {m : ℕ} {os : List Offer} (key : Fin m ↪ OfferType os) :
    (Σ _ : Fin 1,Fin m) ↪ OfferType os :=
  ⟨fun a => key a.2,fun a b h => by
    obtain ⟨i,a⟩ := a
    obtain ⟨j,b⟩ := b
    have hI : i=j := Subsingleton.elim _ _
    have hV := key.injective h
    subst j
    change a=b at hV
    subst b
    rfl⟩

def forwardNamedFree {m : ℕ} {os : List Offer} (key : Fin m ↪ OfferType os) :
    OfferType (trimOffers os (forwardNamedBan key)) ↪ freeIndices (forwardSinglePacket key) where
  toFun T := ⟨thinType _ T,by
    rintro ⟨a,ha⟩
    have hOff := (List.mem_filter.mp (List.mem_toFinset.mp T.property)).2
    have hk : (key a.2).val=T.val := congrArg Subtype.val ha
    have hMem : T.val∈forwardNamedBan key := Finset.mem_image.mpr ⟨a.2,Finset.mem_univ _,hk⟩
    simp [hMem] at hOff⟩
  inj' := fun u v h => Subtype.ext (congrArg (fun a => a.val.val) h)

def forwardNamedPrio {os : List Offer} (x : OfferType os→ℝ) (T : Offer) : ℝ :=
  if h : T∈os.toFinset then x ⟨T,h⟩ else 0

@[simp] theorem forwardNamedPrio_on_type {os : List Offer} (x : OfferType os→ℝ) (T : OfferType os) :
    forwardNamedPrio x T.val=x T := by simp [forwardNamedPrio,T.property]

def forwardNamedJob {Root : Type*} {g : Graph} {os : List Offer} {m B : ℕ}
    (key : Fin m ↪ OfferType os) (caller : Fin m → Call Root g os B)
    (x : OfferType os→ℝ) (i : Fin m) :
    ForwardPaidJob (Address Root g os B) (Call Root g os B) :=
  ⟨caller i,(caller i,key i),fun a => forwardNamedPrio x a.2.val⟩

theorem forward_named_jobs_ban
    {Root : Type*} {g : Graph} {os : List Offer} {m B : ℕ}
    (key : Fin m ↪ OfferType os) (caller : Fin m → Call Root g os B)
    (x : OfferType os→ℝ) :
    ((List.ofFn (forwardNamedJob key caller x)).map ForwardPaidJob.markKind).toFinset =
      forwardNamedBan key := by
  ext T
  simp [forwardNamedBan,List.mem_map,List.mem_ofFn,ForwardPaidJob.markKind,forwardNamedJob]

theorem forward_named_jobs_time
    {Root : Type*} {g : Graph} {os : List Offer} {m B : ℕ}
    (key : Fin m ↪ OfferType os) (caller : Fin m → Call Root g os B)
    (x : OfferType os→ℝ) (ht : StrictMono (fun i => x (key i))) :
    (List.ofFn (forwardNamedJob key caller x)).Pairwise
      (fun A U => A.get A.offer < U.get U.offer) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn,forwardNamedJob,forwardNamedPrio_on_type]
  apply ht
  exact hij

theorem forward_certifiedFiber_change_clock_key
    {X J Y I K : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype J]
    {Addr : J → Type*} [∀ j,Fintype (Addr j)]
    (run₁ : (j : J) → X → List (Addr j) × Bool)
    (run₂ : (j : J) → Y → List (Addr j) × Bool)
    (kind : (Σ j,Addr j) → I) (kind' : (Σ j,Addr j) → K)
    (f : K ↪ I) (hkind : ∀ p,f (kind' p)=kind p)
    (x : X) (y : Y) (hRun : ∀ j,run₁ j x=run₂ j y) :
    certifiedFiber run₁ kind x → certifiedFiber run₂ kind' y := by
  intro h
  refine ⟨fun j => hRun j ▸ h.1 j,?_ ,?_⟩
  · intro j
    have hn := h.2.1 j
    rw [hRun] at hn
    apply List.Nodup.of_map (f:=f)
    simpa only [List.map_map,Function.comp_def,hkind] using hn
  · intro j i hn
    apply List.disjoint_left.mpr
    intro T hT₁ hT₂
    have hD := h.2.2 j i hn
    rw [hRun,hRun] at hD
    have hM (z : J) (hz : T∈((run₂ z y).1.map (fun a => kind' ⟨z,a⟩))) :
        f T∈((run₂ z y).1.map (fun a => kind ⟨z,a⟩)) := by
      obtain ⟨a,ha,he⟩ := List.mem_map.mp hz
      exact List.mem_map.mpr ⟨a,ha,(hkind _).symm.trans (congrArg f he)⟩
    exact List.disjoint_left.mp hD (hM j hT₁) (hM i hT₂)

set_option maxHeartbeats 800000 in
theorem forward_named_slots_certifies
    {Root : Type*} {g : Graph} {os : List Offer} {m B : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (key : Fin m ↪ OfferType os) (caller : Fin m → Call Root g os B)
    (x : OfferType os→ℝ) (hx : Function.Injective x)
    (ht : StrictMono (fun i => x (key i)))
    (k : ℕ) (seen : Finset ℕ) (seed : Finset Edge)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2) (hSeed : seed⊆within seen g.toFinset)
    (hEnabled : ∀ T∈os,enabled seed T=true)
    (hCat : ∀ i,(caller i,key i)∈catalog (caller i))
    (hPrev : ∀ i : Fin m,∀ e∈(physicalCall (caller i)).focus,
      e∈seed ∨ ∃ j : Fin m,j < i ∧ e∈faceEdges (key j).val)
    (hDepth : ∀ i,k+(nextCall (caller i,key i)).history.back.length≤B+1)
    (hPass : ∀ i,(timed (fun a : Address Root g os B => x a.2) catalog nextCall k
      (nextCall (caller i,key i)) (x (key i))).2=true)
    (hZero : extraSnapshot (actualPresentation Root g os B hinit) seed seen
      (forwardPaidCompilation (actualPresentation Root g os B hinit) k
        (List.ofFn (forwardNamedJob key caller x)))=∅) :
    certifiedFiber (Addr := fun _ : Fin m => Address Unit g (trimOffers os (forwardNamedBan key)) B)
      (fun i (_ : Unit) =>
        (reducedAssay (forwardNamedBan key) k (x (key i)) (nextCall (caller i,key i))).run
          (fun a => x (thinType _ a.2)))
      (fun p => p.2.2.val) () := by
  classical
  let P := actualPresentation Root g os B hinit
  let J := forwardNamedJob key caller x
  let jobs := List.ofFn J
  let cast : Fin jobs.length ≃ Fin m := finCongr List.length_ofFn
  have hJ (i : Fin jobs.length) : jobs.get i=J (cast i) := List.get_ofFn J i
  have hTime := forward_named_jobs_time key caller x ht
  have hPrior (i : Fin jobs.length) (e : Edge)
      (he : e∈(physicalCall (jobs.get i).caller).focus) :
      e∈seed ∨ ∃ j : Fin jobs.length,j < i ∧ e∈faceEdges (jobs.get j).markKind := by
    rw [hJ] at he
    rcases hPrev (cast i) e he with hh|⟨j,hj,hjF⟩
    · exact Or.inl hh
    · refine Or.inr ⟨cast.symm j,hj,?_⟩
      rw [hJ,Equiv.apply_symm_apply]
      exact hjF
  have hReady := forward_jobs_ready_from_earlier_face_support P seen seed
    (fun e he => (Finset.mem_filter.mp (hSeed he)).2) jobs
    (fun i => by rw [hJ]; exact hCat (cast i))
    (fun i e he => hPrior i e he)
  have hAll := canonical_reduce_clean_forward_family hinit (forwardNamedPrio x)
    (by intro a b h; simp only [forwardNamedPrio_on_type] at h; exact hx h)
    k jobs seen seed hCanon hSeed hEnabled hReady
    (fun U hU => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hU; rfl)
    hTime hPrior
    (fun U hU => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hU; exact hDepth i)
    (fun U hU => by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hU
      simpa only [J,forwardNamedJob,forwardNamedPrio_on_type] using hPass i)
    hZero
  let SA := Address Unit g (trimOffers os (forwardNamedBan key)) B
  let R : Fin m → Unit → List SA × Bool := fun i _ =>
    (reducedAssay (forwardNamedBan key) k (x (key i)) (nextCall (caller i,key i))).run
      (fun a => x (thinType _ a.2))
  let kind : (Σ j : Fin jobs.length, SA) → Offer := fun p => p.2.2.val
  have hC : certifiedFiber (Addr := fun _ : Fin jobs.length => SA)
      (fun j u => R (cast j) u) kind () := by
    dsimp only at hAll
    have hB : (jobs.map ForwardPaidJob.markKind).toFinset=forwardNamedBan key :=
      forward_named_jobs_ban key caller x
    generalize hban0 : (jobs.map ForwardPaidJob.markKind).toFinset=ban0 at hAll
    have hben : ban0 = forwardNamedBan key := hban0.symm.trans hB
    clear hban0
    subst ban0
    simp only [hJ,J,forwardNamedJob,forwardNamedPrio_on_type] at hAll
    change certifiedFiber (Addr := fun _ : Fin jobs.length => SA) _ kind () at hAll
    have hFree : (fun a : SA => forwardNamedPrio x a.2.val)=
        (fun a => x (thinType (forwardNamedBan key) a.2)) := by
      funext a
      exact forwardNamedPrio_on_type x (thinType (forwardNamedBan key) a.2)
    rw [hFree] at hAll
    exact hAll
  refine ⟨?_,?_,?_⟩
  · intro i
    simpa only [Equiv.apply_symm_apply] using hC.1 (cast.symm i)
  · intro i
    simpa only [Equiv.apply_symm_apply] using hC.2.1 (cast.symm i)
  · intro i j hN
    have hNN : cast.symm i≠cast.symm j := fun h => hN (cast.symm.injective h)
    simpa only [Equiv.apply_symm_apply] using hC.2.2 (cast.symm i) (cast.symm j) hNN

end
end JSP960.TrueFourCycle

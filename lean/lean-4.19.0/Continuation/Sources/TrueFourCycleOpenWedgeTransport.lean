module

public import TrueFourCycleDummyClosure
public import BookJointSurvivalCombineChecks
public import BookPrivateCavityRoots
public import BookPrivateCavityDisjointRoot
public import BookPrivateCavityHost
public import BookPrivateCavityDepth
@[expose] public section

/-! Actual candidates do not use the dummy geometric edge.  The
measurable projection is taken from a fixed address injection, not
from a tape-dependent collection of reads. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.Replay
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set MeasureTheory

noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g g' : Graph} {os : List Offer} {B : ℕ}

def closureAddressEmbedding (h : g.toFinset ⊆ g'.toFinset) :
    Address Root g os B ↪ Address Root g' os B where
  toFun := closureAddress h
  inj' := by
    rintro ⟨⟨r,H,f,p⟩,T⟩ ⟨⟨r',H',f',p'⟩,T'⟩ he
    simp only [closureAddress,closureCall,Prod.mk.injEq,Call.mk.injEq] at he
    obtain ⟨⟨hr,hH,hf,hp⟩,hT⟩ := he
    have hff := Finset.map_injective (closureHostEdge h) hf
    subst r'; subst H'; subst f'; subst p'; subst T'
    rfl

theorem closure_callMass [Fintype Root]
    (h : g.toFinset ⊆ g'.toFinset)
    (hReal : ∀ T : OfferType os,∀ e∈T.val.edges,e∈g.toFinset)
    (c : Call Root g os B) (q : ℕ) (t : ℝ) :
    callMass (closureCall h c) q t = callMass c q t := by
  classical
  let e := closureAddressEmbedding (Root:=Root) (os:=os) (B:=B) h
  let pull (x : Address Root g' os B→ℝ) := fun a=>x (e a)
  have hm := FirstRead.clock_marginal_embedding clockMeasure e
  have hPre : rootPass (closureCall h c) q t=pull ⁻¹' rootPass c q t := by
    ext x
    have he := closure_preserves_timed_bit h hReal (pull x) x (fun _=>rfl) q c t
    have h₁ : (timed x catalog nextCall q (closureCall h c) t).2 =
        ((callScan (closureCall h c) q t).run x).2 :=
      congrArg Prod.snd (timed_reads x catalog nextCall q (closureCall h c) t)
    have h₂ : (timed (pull x) catalog nextCall q c t).2 =
        ((callScan c q t).run (pull x)).2 :=
      congrArg Prod.snd (timed_reads (pull x) catalog nextCall q c t)
    exact Iff.of_eq (congrArg (fun b : Bool=>b=true) (h₁.symm.trans (he.trans h₂)))
  have hM : MeasurableSet (rootPass c q t) := by
    simpa only [id,Set.preimage_id] using rootPass_measurable c q t id measurable_pi_apply
  change (PriorityClockLaw.clockMeasure clockMeasure) (rootPass (closureCall h c) q t)=
    (PriorityClockLaw.clockMeasure clockMeasure) (rootPass c q t)
  rw [hPre]
  exact hm.measure_preimage hM.nullMeasurableSet

private theorem physical_singleton_survival_value
    {A : Type*} [Fintype A] (hw : ∀ T∈os.toFinset,Eligible g T) (e : HostEdge g)
    (q : ℕ) (hq : q≤B) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (a : A) :
      callMass (rootCall (os:=os) (L:=B) a {e}) (q+1) t=
        ENNReal.ofReal ((physicalCatalog g os.toFinset hw).survive
          ((physicalCatalog g os.toFinset hw).depthHit (q+1)) e t) := by
    let c := rootCall (os:=os) (L:=B) a {e}
    have hc : DisjointFocus hw c := by
      intro x y hx hy hxy
      change x∈({e}:Finset (HostEdge g)) at hx
      change y∈({e}:Finset (HostEdge g)) at hy
      exact (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
    have hCap : q+1=0 ∨ c.history.back.length+(q+1-1)≤B := by
      right
      simpa [c,rootCall,History.empty] using hq
    change callMass c (q+1) t=_
    unfold callMass
    rw [physical_eager_probability_of_disjoint hw (q+1) c hc hCap t ht,
      physicalTapePass]
    simp only [c,rootCall,Finset.prod_singleton]
    exact tape_survival_root (physicalCatalog g os.toFinset hw) (q+1) e t ht

/-- The root tag changes only the names of independent private clocks,
not the underlying physical singleton assay. -/
theorem physical_singleton_callMass_retag
    {R S : Type*} [Fintype R] [Fintype S]
    (hw : ∀ T∈os.toFinset,Eligible g T) (e : HostEdge g)
    (r : R) (s : S) (q : ℕ) (hq : q≤B) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    callMass (rootCall (os:=os) (L:=B) r {e}) (q+1) t=
      callMass (rootCall (os:=os) (L:=B) s {e}) (q+1) t := by
  classical
  exact (physical_singleton_survival_value hw e q hq t ht r).trans
    (physical_singleton_survival_value hw e q hq t ht s).symm

theorem catalog_depthHit_of_same_rows_and_children
    {E E' T : Type*} [DecidableEq T]
    (A : Catalog (E:=E) (T:=T)) (C : Catalog (E:=E') (T:=T))
    (e : E↪E')
    (hr : ∀ a,C.offers (e a)=A.offers a)
    (hc : ∀ a p,p∈A.offers a →
      (C.left (e a) p=e (A.left a p) ∧ C.right (e a) p=e (A.right a p)) ∨
      (C.left (e a) p=e (A.right a p) ∧ C.right (e a) p=e (A.left a p)))
    (q : ℕ) :
    ∀ a p,p∈A.offers a → ∀ t,C.depthHit q (e a) p t=A.depthHit q a p t := by
  induction q with
  | zero => simp [Catalog.depthHit]
  | succ q ih =>
    intro a p hp t
    have hO (b : E) (s : ℝ) :
        C.omit (C.depthHit q) (e b) p s=A.omit (A.depthHit q) b p s := by
      unfold Catalog.omit
      rw [hr b]
      apply Finset.prod_congr rfl
      intro z hz
      rw [ih b z (Finset.mem_of_mem_erase hz) s]
    simp only [Catalog.depthHit]
    apply intervalIntegral.integral_congr
    intro s _
    rcases hc a p hp with ⟨hL,hR⟩|⟨hL,hR⟩
    · simp only [hL,hR,hO]
    · simpa only [hL,hR,hO] using
        mul_comm (A.omit (A.depthHit q) (A.right a p) p s)
          (A.omit (A.depthHit q) (A.left a p) p s)

theorem catalog_omit_of_same_rows_and_children
    {E E' T : Type*} [DecidableEq T]
    (A : Catalog (E:=E) (T:=T)) (C : Catalog (E:=E') (T:=T))
    (e : E↪E')
    (hr : ∀ a,C.offers (e a)=A.offers a)
    (hc : ∀ a p,p∈A.offers a →
      (C.left (e a) p=e (A.left a p) ∧ C.right (e a) p=e (A.right a p)) ∨
      (C.left (e a) p=e (A.right a p) ∧ C.right (e a) p=e (A.left a p)))
    (q : ℕ) (a : E) (p : T) (t : ℝ) :
    C.omit (C.depthHit q) (e a) p t=A.omit (A.depthHit q) a p t := by
  unfold Catalog.omit
  rw [hr a]
  apply Finset.prod_congr rfl
  intro z hz
  rw [catalog_depthHit_of_same_rows_and_children A C e hr hc q a z
    (Finset.mem_of_mem_erase hz) t]

/-- Offers not already in the real host are impossible in the retained
pool. Child orientations may change because the finite choice is not
canonical, but their unordered physical pair is unchanged. -/
theorem closure_physicalCatalog_child_transport
    (h : g.toFinset ⊆ g'.toFinset) (pool : Finset Offer)
    (hw : ∀ T∈pool,Eligible g T) (hw' : ∀ T∈pool,Eligible g' T) :
    let A := physicalCatalog g pool hw
    let C := physicalCatalog g' pool hw'
    let e := closureHostEdge h
    (∀ a,C.offers (e a)=A.offers a) ∧
    (∀ a p,p∈A.offers a →
      (C.left (e a) p=e (A.left a p) ∧ C.right (e a) p=e (A.right a p)) ∨
      (C.left (e a) p=e (A.right a p) ∧ C.right (e a) p=e (A.left a p))) := by
  classical
  intro A C e
  have hRows (a : CutEdge g) : C.offers (e a)=A.offers a := by
    ext p
    exact (mem_physicalCatalog g' pool hw' p (e a)).trans
      (mem_physicalCatalog g pool hw p a).symm
  refine ⟨hRows,?_⟩
  intro a p hp
  have hF : a∈physicalFace g pool hw p :=
    (mem_physicalFace g pool hw p a).mpr ((mem_physicalCatalog g pool hw p a).mp hp)
  have hF' : e a∈physicalFace g' pool hw' p :=
    (mem_physicalFace g' pool hw' p (e a)).mpr ((mem_physicalCatalog g pool hw p a).mp hp)
  have ha := (cutCatalog_children pool.attach (physicalFace g pool hw)
    (physicalFace_card g pool hw) a p hF).1
  have ha' := cutCatalog_children pool.attach (physicalFace g' pool hw')
    (physicalFace_card g' pool hw') (e a) p hF'
  change (physicalFace g pool hw p).erase a={A.left a p,A.right a p} at ha
  change (physicalFace g' pool hw' p).erase (e a)={C.left (e a) p,C.right (e a) p} ∧
    C.left (e a) p≠C.right (e a) p at ha'
  have hEq : ((physicalFace g pool hw p).erase a).map e=
      (physicalFace g' pool hw' p).erase (e a) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨hne,hz⟩ := Finset.mem_erase.mp hz
      exact Finset.mem_erase.mpr ⟨fun hh=>hne (e.injective hh),
        (mem_physicalFace g' pool hw' p (e z)).mpr ((mem_physicalFace g pool hw p z).mp hz)⟩
    · intro hy
      obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
      have hh := (mem_physicalFace g' pool hw' p y).mp hy
      let z : CutEdge g := ⟨y.val,List.mem_toFinset.mpr
        ((eligible_iff_edges.mp (hw p.val p.property)) y.val (mem_faceEdges.mp hh))⟩
      have hzy : e z=y := Subtype.ext rfl
      exact Finset.mem_map.mpr ⟨z,Finset.mem_erase.mpr ⟨fun hz=>hne (hzy.symm.trans
        (congrArg e hz)),(mem_physicalFace g pool hw p z).mpr hh⟩,hzy⟩
  rw [ha,ha'.1] at hEq
  have hPair : ({e (A.left a p),e (A.right a p)}:Finset (CutEdge g'))=
      {C.left (e a) p,C.right (e a) p} := by simpa only [Finset.map_insert,Finset.map_singleton] using hEq
  have hL : C.left (e a) p=e (A.left a p) ∨ C.left (e a) p=e (A.right a p) := by
    have hh : C.left (e a) p∈({e (A.left a p),e (A.right a p)}:Finset (CutEdge g')) := by
      rw [hPair]
      simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
  have hR : C.right (e a) p=e (A.left a p) ∨ C.right (e a) p=e (A.right a p) := by
    have hh : C.right (e a) p∈({e (A.left a p),e (A.right a p)}:Finset (CutEdge g')) := by
      rw [hPair]
      simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
  rcases hL with hL|hL <;> rcases hR with hR|hR
  · exact (ha'.2 (hL.trans hR.symm)).elim
  · exact Or.inl ⟨hL,hR⟩
  · exact Or.inr ⟨hL,hR⟩
  · exact (ha'.2 (hL.trans hR.symm)).elim

theorem closure_omit_rate (h : g.toFinset⊆g'.toFinset) (pool : Finset Offer)
    (hw : ∀ T∈pool,Eligible g T) (hw' : ∀ T∈pool,Eligible g' T)
    (q : ℕ) (a : CutEdge g') (p : CutFace pool)
    (hp : p∈(physicalCatalog g' pool hw').offers a) (t : ℝ) :
    ∃ f : CutEdge g, (closureHostEdge h) f=a ∧
      p∈(physicalCatalog g pool hw).offers f ∧
      (physicalCatalog g' pool hw').omit ((physicalCatalog g' pool hw').depthHit q) a p t=
        (physicalCatalog g pool hw).omit ((physicalCatalog g pool hw).depthHit q) f p t := by
  let A := physicalCatalog g pool hw
  let C := physicalCatalog g' pool hw'
  let e := closureHostEdge h
  have hf := (mem_physicalCatalog g' pool hw' p a).mp hp
  let f : CutEdge g := ⟨a.val,List.mem_toFinset.mpr
    ((eligible_iff_edges.mp (hw p.val p.property)) a.val (mem_faceEdges.mp hf))⟩
  have he : e f=a := Subtype.ext rfl
  have H := closure_physicalCatalog_child_transport h pool hw hw'
  refine ⟨f,he,(mem_physicalCatalog g pool hw p f).mpr hf,?_⟩
  rw [←he]
  exact catalog_omit_of_same_rows_and_children A C e H.1 H.2 q f p t

#print axioms closure_callMass
#print axioms physical_singleton_callMass_retag
end
end JSP960.TrueFourCycle

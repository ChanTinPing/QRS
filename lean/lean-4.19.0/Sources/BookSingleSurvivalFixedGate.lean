module

public import BookSingleSurvivalCodeEvent
@[expose] public section

/-! # A finite code carries a deterministic guard on the prefix -/
namespace JSP960.BookSingleSurvival.FixedGate
open MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open Catalog Visits PathLayout SeedOrigin Chronological CanonicalDefect ActualSpines
open CodeEvent ShortCodeHit HostFreeShape ConcreteBlocks FirstKeep BlockAssembly
open scoped List ENNReal BigOperators
universe u
noncomputable section
variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
variable {v₀ n a b c : Nat}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _

def Enabled (code : Code n v₀ a b c) (physical : Fin 4 → Finset Edge)
    (seed : Finset Edge) (uLabels : Fin v₀ → Nat) : Prop :=
  ∃ E, code.Supports physical seed uLabels E ∧ seed.card+2*(a+b+c)+1 ≤ E.card

theorem support_has_seed (code : Code n v₀ a b c) (physical : Fin 4 → Finset Edge)
    (seed : Finset Edge) (uLabels : Fin v₀ → Nat) (E : Finset Edge)
    (h : code.Supports physical seed uLabels E) : seed ⊆ E := by
  obtain ⟨p,l,r,_,rfl⟩ := h
  exact Finset.subset_union_left.trans Finset.subset_union_left

/-- Choose a fixed sub-support of the exact charged size. The
choice is over the host-free decoded shape, never over a realization
of the random prefix graph. -/
theorem guard_exists (code : Code n v₀ a b c) (physical : Fin 4 → Finset Edge)
    (seed : Finset Edge) (uLabels : Fin v₀ → Nat)
    (h : Enabled code physical seed uLabels) :
    ∃ F, seed ⊆ F ∧ F.card = seed.card+2*(a+b+c)+1 ∧
      ∀ E, code.Supports physical seed uLabels E → F ⊆ E := by
  obtain ⟨E,hE,hCard⟩ := h
  have hSeed := support_has_seed code physical seed uLabels E hE
  have hN : 2*(a+b+c)+1 ≤ (E \ seed).card := by rw [Finset.card_sdiff_of_subset hSeed]; omega
  obtain ⟨F,hF,hFC⟩ := Finset.exists_subset_card_eq hN
  refine ⟨seed ∪ F,Finset.subset_union_left,?_,?_⟩
  · rw [Finset.card_union_of_disjoint ((Finset.disjoint_sdiff (s:=seed) (t:=E)).mono_right hF),hFC]
    omega
  · intro E' hE'
    rw [← code.support_unique physical seed uLabels E E' hE hE']
    exact Finset.union_subset hSeed (hF.trans Finset.sdiff_subset)

def guard (code : Code n v₀ a b c) (physical : Fin 4 → Finset Edge)
    (seed : Finset Edge) (uLabels : Fin v₀ → Nat) : Finset Edge := by
  classical
  exact if h : Enabled code physical seed uLabels then Classical.choose (guard_exists _ _ _ _ h) else ∅

theorem guard_spec (code : Code n v₀ a b c) (physical : Fin 4 → Finset Edge)
    (seed : Finset Edge) (uLabels : Fin v₀ → Nat) (h : Enabled code physical seed uLabels) :
    seed ⊆ guard code physical seed uLabels ∧
    (guard code physical seed uLabels).card = seed.card+2*(a+b+c)+1 ∧
     ∀ E, code.Supports physical seed uLabels E → guard code physical seed uLabels ⊆ E := by
  classical
  rw [guard,dite_eq_left h]
  exact Classical.choose_spec (guard_exists _ _ _ _ h)

section Events
variable [Fintype Root] [DecidableEq Root]

def guardedEvent (code : Code n v₀ a b c) (physical : Fin 4 → Finset Edge)
    (seed : Finset Edge) (labels : Fin v₀ → Nat)
    (root : Fin 4 → Root) (focus : Root → Finset (HostEdge g))
    (fuel d : Nat) (hCap : fuel ≤ L+1) (t : ℝ) :
    Set (∀ i : Owner Root os, TapeAt (g:=g) (L:=L) i) := by
  classical
  exact if Enabled code physical seed labels ∧ guard code physical seed labels ⊆ g.toFinset
    then event code root focus fuel d hCap t else ∅

theorem guarded_event_measurable (code : Code n v₀ a b c) (physical : Fin 4 → Finset Edge)
    (seed : Finset Edge) (labels : Fin v₀ → Nat)
    (root : Fin 4 → Root) (focus : Root → Finset (HostEdge g))
    (fuel d : Nat) (hCap : fuel ≤ L+1) (t : ℝ) :
    MeasurableSet (guardedEvent (os:=os) code physical seed labels root focus fuel d hCap t) := by
  classical
  unfold guardedEvent
  split
  · exact event_measurable (os:=os) _ _ _ _ _ _ _
  · exact MeasurableSet.empty

theorem actual_short_guarded
    (hinit : ∀ T ∈ os, Eligible g T)
    (roots : Fin 4 → Root) (focus : Root → Finset (HostEdge g))
    (physical : Fin 4 → Finset Edge)
    (hPhysical : ∀ i, physicalFocus (focus (roots i)) = physical i)
    (i₁ i₂ : Fin 4) (r s : Call Root g os L)
    (hr : r = rootCall (roots i₁) (focus (roots i₁)))
    (hs : s = rootCall (roots i₂) (focus (roots i₂)))
    (hR : SeedAndAncestors.Regular (physicalCall r))
    (hS : SeedAndAncestors.Regular (physicalCall s))
    (fuel : ℕ) (hCap : fuel ≤ L+1) (t : ℝ)
    (get : ∀ i : Owner Root os, TapeAt (g:=g) (L:=L) i)
    (hUnit : get ∈ LongBin.unitTapes)
    (pre post : List (Event (Op Root g os L))) (q : Op Root g os L)
    (hSplit : trace r s fuel t t (flatten firstBlock get) = pre.map erase ++ .enter q.1 :: post.map erase)
    (hN : (trace r s fuel t t (flatten firstBlock get)).Nodup)
    (G : ExtraAt (spec hinit (fun a => a = r ∨ a = s)) pre.reverse q)
    (seed : Finset Edge) (U : Finset Nat) (hO : Origin seed U G.before.state)
    (hSeed : seed ⊆ g.toFinset)
    (d : ℕ) (uLabels : Fin v₀ → Nat) (hU : U = Finset.univ.image uLabels)
    (hVert : ∀ T ∈ os, ∀ x ∈ faceVerts T, x < n)
    (hShort : ∀ a : Address Root g os L, .enter a ∈ pre.map erase ++ [.enter q.1] →
      a.1.history.back.length+1 < d) :
    ∃ (a b c : Fin d) (code : Code n v₀ a.1 b.1 c.1),
      get ∈ guardedEvent code physical seed uLabels roots focus fuel d hCap t := by
  classical
  obtain ⟨X,S,labels,tag,hXR,hXS,hPL,hQL,hL,hR',hD,hSupport⟩ :=
    encoded_short_defect hinit roots focus i₁ i₂ r s hr hs hR hS fuel hCap t
      (flatten firstBlock get) pre post q hSplit hN G seed U hO hSeed v₀ n d uLabels hU hVert hShort
  let a : Fin d := ⟨X.lenStem,by
    have h := hPL; rw [List.length_append] at h
    unfold Layout.lenStem; omega⟩
  let b : Fin d := ⟨X.lenLeft,by
    have h := hPL; rw [List.length_append] at h
    unfold Layout.lenLeft; omega⟩
  let c : Fin d := ⟨X.lenRight,by
    have h := hQL; rw [List.length_append] at h
    unfold Layout.lenRight; omega⟩
  let code : Code n v₀ a.1 b.1 c.1 := ((S,labels),tag)
  have hf : code.Fits roots focus X :=
    ⟨hXR,hXS,rfl,rfl,rfl,hD⟩
  let E := support seed (((X.stem++X.left)++(X.stem++X.right)).map Subtype.val)
    (code.endpoints uLabels).1 (code.endpoints uLabels).2
  have hSupp : code.Supports physical seed uLabels E := by
    refine ⟨X.stem.map Subtype.val,X.left.map Subtype.val,X.right.map Subtype.val,?_,?_⟩
    · change PhysicalDecodes S physical (fun i => (labels i).val)
        (X.stem.map Subtype.val) (X.left.map Subtype.val) (X.right.map Subtype.val)
      simpa only [hPhysical] using hD
    · simp only [E,List.map_append]
  have hE : Enabled code physical seed uLabels := ⟨E,hSupp,hSupport.1⟩
  have hG : guard code physical seed uLabels ⊆ g.toFinset :=
    ((guard_spec code physical seed uLabels hE).2.2 E hSupp).trans hSupport.2
  refine ⟨a,b,c,code,?_⟩
  rw [guardedEvent,ite_eq_left ⟨hE,hG⟩]
  exact event_of_actual_paths code roots focus fuel d hCap t X hf ⟨hPL,hQL⟩ get hL hR' hUnit

/-- A tracked scan of the true pair has exactly the three cover
alternatives needed for the finite loss: deep entry, initial extra
edge, or a guarded finite short witness. -/
theorem actual_pair_cover
    (hinit : ∀ T ∈ os, Eligible g T)
    (roots : Fin 4 → Root) (focus : Root → Finset (HostEdge g))
    (physical : Fin 4 → Finset Edge)
    (hPhysical : ∀ i, physicalFocus (focus (roots i)) = physical i)
    (i₁ i₂ : Fin 4) (r s : Call Root g os L)
    (hr : r = rootCall (roots i₁) (focus (roots i₁)))
    (hs : s = rootCall (roots i₂) (focus (roots i₂)))
    (hR : SeedAndAncestors.Regular (physicalCall r))
    (hS : SeedAndAncestors.Regular (physicalCall s))
    (hNe : r.root ≠ s.root)
    (fuel : ℕ) (hCap : fuel ≤ L+1) (t : ℝ)
    (get : ∀ i : Owner Root os, TapeAt (g:=g) (L:=L) i)
    (hUnit : get ∈ LongBin.unitTapes)
    (seed : Finset Edge) (U : Finset Nat) (hSeed : seed ⊆ g.toFinset)
    (hCan : ∀ e ∈ seed, e.1 < e.2)
    (hKnown : ∀ e ∈ seed, e.1 ∈ U ∧ e.2 ∈ U)
    (hFree : ∀ T : Offer, ¬faceEdges T ⊆ seed)
    (owner : Edge → Call Root g os L)
    (hOwnerR : ∀ e ∈ (physicalCall r).focus, e ∈ seed ∧ owner e = r)
    (hOwnerS : ∀ e ∈ (physicalCall s).focus, e ∈ seed ∧ owner e = s)
    (d : ℕ) (uLabels : Fin v₀ → Nat) (hU : U = Finset.univ.image uLabels)
    (hVert : ∀ T ∈ os, ∀ x ∈ faceVerts T, x < n)
    (hFail : ¬NoConflict (fun o : Address Root g os L => o.2.1)
        (words (trace r s fuel t t (flatten firstBlock get)))) :
    get ∈ LongBin.deepUnrestricted (roots i₁) focus fuel t d ∨
    get ∈ LongBin.deepUnrestricted (roots i₂) focus fuel t d ∨
    (∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ edge x y ∈ g.toFinset ∧ edge x y ∉ seed) ∨
    ∃ (a b c : Fin d) (code : Code n v₀ a.1 b.1 c.1),
      get ∈ guardedEvent code physical seed uLabels roots focus fuel d hCap t := by
  let f := flatten firstBlock get
  let tr := trace r s fuel t t f
  have hCr : fuel + r.history.back.length ≤ L+1 := by simpa [hr,rootCall,History.empty] using hCap
  have hCs : fuel + s.history.back.length ≤ L+1 := by simpa [hs,rootCall,History.empty] using hCap
  have hN := VisitUnique.two_canonical_replays_nodup r s fuel t t f hCr hCs hNe
  have hLeg : ∀ e ∈ tr, Legal e.address := by
    intro e he
    rcases List.mem_append.mp he with he|he
    · exact TapeSupport.event_catalog_regular hinit r hR fuel t f e he
    · exact TapeSupport.event_catalog_regular hinit s hS fuel t f e he
  have hRaw : RawSupport (fun a => a = r ∨ a = s) tr := by
    intro pre e post h
    rcases (TapeSupport.pair_of_replays_admits_actual_prefix hinit r s hR hS fuel t t f hCr hCs hNe h).2 with hl|hr|hi
    · exact Or.inl (Or.inl hl)
    · exact Or.inl (Or.inr hr)
    · exact Or.inr hi
  have hOwn : ∀ c, (c = r ∨ c = s) → ∀ e ∈ (physicalCall c).focus, e ∈ seed ∧ owner e = c := by
    intro c hc
    rcases hc with rfl|rfl
    · exact hOwnerR
    · exact hOwnerS
  rcases short_or_long_tracked_defect hinit (fun a => a = r ∨ a = s) tr hLeg hRaw hN d
      seed U hCan hKnown hSeed hFree owner hOwn hFail with hLong | hInit | ⟨pre,q,post,hShort,hShortQ,G,hO⟩
  · obtain ⟨o,ho,hD⟩ := hLong
    rcases List.mem_append.mp ho with ho|ho
    · exact Or.inl ⟨o,hr ▸ ho,hD⟩
    · exact Or.inr (Or.inl ⟨o,hs ▸ ho,hD⟩)
  · exact Or.inr (Or.inr (Or.inl hInit))
  · right; right; right
    let short := RareCover.stopBefore (RareCover.longAt d) tr
    change short = pre.map erase ++ .enter q.1 :: post.map erase at hShort
    obtain ⟨tail,hTail⟩ := RareCover.stopBefore_prefix (RareCover.longAt d) tr
    have hLegalTail : ∀ e ∈ tail, Legal e.address := by
      intro e he
      exact hLeg e (hTail ▸ List.mem_append_right _ he)
    let extra := lift tail hLegalTail
    have hSplit : tr = pre.map erase ++ .enter q.1 :: (post++extra).map erase := by
      calc
        tr = short++tail := hTail.symm
        _ = _ := by
          rw [hShort,List.map_append,show extra.map erase = tail from erase_lift _ _,List.append_assoc]
          rfl
    have hShortAll (a : Address Root g os L)
        (ha : .enter a ∈ pre.map erase ++ [.enter q.1]) :
        a.1.history.back.length+1 < d := by
      have hm : .enter a ∈ short := by
        rw [hShort]
        rcases List.mem_append.mp ha with hh|hh
        · exact List.mem_append_left _ hh
        · obtain he := List.mem_singleton.mp hh
          rw [he]
          exact List.mem_append_right _ List.mem_cons_self
      simpa [RareCover.longAt] using RareCover.stopBefore_safe _ _ _ hm
    exact actual_short_guarded hinit roots focus physical hPhysical i₁ i₂ r s hr hs hR hS
      fuel hCap t get hUnit pre (post++extra) q hSplit hN G seed U hO hSeed d uLabels hU hVert hShortAll

end Events

end
end JSP960.BookSingleSurvival.FixedGate


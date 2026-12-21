module

public import BookSingleSurvivalShapeCode
public import BookSingleSurvivalAnnealedBudget
@[expose] public section

/-! # Annealed templates must have a support independent of the host -/
namespace JSP960.BookSingleSurvival.HostFreeShape

open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open Catalog Visits ShapeCode
open scoped List
universe u
noncomputable section
variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _

/-- Only the current physical focus, one pivot bit, and the new label
enter the code, not whether other edges happen to be present. -/
def PhysicalCandidate (F : Finset Edge) (b : Bool) (z : Nat) (a : Offer) : Prop :=
  ∃ x y, pivotChoice F b = some (edge x y) ∧ faceVerts a = {x,y,z}

theorem physical_candidate_unique {F : Finset Edge} {b : Bool} {z : Nat} {a a' : Offer}
    (h : PhysicalCandidate F b z a) (h' : PhysicalCandidate F b z a') : a = a' := by
  obtain ⟨x,y,he,hV⟩ := h
  obtain ⟨x',y',he',hV'⟩ := h'
  apply offer_eq_of_verts_eq
  rw [hV,hV']
  rcases edge_eq_iff.mp (Option.some.inj (he.symm.trans he')) with h | h
  · simp [h.1,h.2]
  · rw [h.1,h.2]
    exact Finset.insert_comm _ _ _

def focusAfter (F : Finset Edge) (p : List Offer) : Finset Edge :=
  p.foldl (fun F a => faceEdges a \ F) F

def PhysicalPath (F : Finset Edge) : List (Bool × Nat) → List Offer → Prop
  | [], [] => True
  | (b,z)::cs, a::as => PhysicalCandidate F b z a ∧ PhysicalPath (faceEdges a \ F) cs as
  | _, _ => False

theorem physical_path_unique (F : Finset Edge) (codes : List (Bool × Nat))
    (p q : List Offer) (hp : PhysicalPath F codes p) (hq : PhysicalPath F codes q) :
    p = q := by
  induction codes generalizing F p q with
  | nil => cases p <;> cases q <;> simp_all [PhysicalPath]
  | cons h tail ih =>
    obtain ⟨b,z⟩ := h
    cases p with
    | nil => exact (False.elim hp)
    | cons a as =>
      cases q with
      | nil => exact (False.elim hq)
      | cons a' as' =>
        have he := physical_candidate_unique hp.1 hq.1
        subst a'
        exact congrArg (List.cons a) (ih (faceEdges a \ F) as as' hp.2 hq.2)

theorem physical_focus_step (hw : ∀ T ∈ os, Eligible g T)
    (o : Address Root g os L) :
    (physicalCall (nextCall o)).focus =
      faceEdges o.2.1 \ (physicalCall o.1).focus := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp he
    have h' : q.1 ∈ o.2.1.edges ∧ q.1 ∉ physicalFocus o.1.focus := by
      simpa [nextCall] using hq
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr h'.1,h'.2⟩
  · intro he
    obtain ⟨heT,heF⟩ := Finset.mem_sdiff.mp he
    have he' : e ∈ o.2.1.edges := List.mem_toFinset.mp heT
    have heG := eligible_iff_edges.mp (hw _ (List.mem_toFinset.mp o.2.2)) e he'
    let q : HostEdge g := ⟨e,List.mem_toFinset.mpr heG⟩
    exact Finset.mem_map.mpr ⟨q,by simpa [nextCall,q,physicalCall] using And.intro he' heF,rfl⟩

theorem physical_follow (hw : ∀ T ∈ os, Eligible g T)
    (c : Call Root g os L) (p : List (OfferType os)) :
    (physicalCall (follow c p)).focus = focusAfter (physicalCall c).focus (p.map Subtype.val) := by
  induction p generalizing c with
  | nil => rfl
  | cons a p ih =>
    change (physicalCall (follow (nextCall (c,a)) p)).focus =
      focusAfter (faceEdges a.1 \ (physicalCall c).focus) (p.map Subtype.val)
    rw [ih,physical_focus_step hw (c,a)]

theorem code_erases_to_physical (hw : ∀ T ∈ os, Eligible g T)
    (c : Call Root g os L) (codes : List (Bool × Nat)) (p : List (OfferType os))
    (hp : PathCode c codes p) :
    PhysicalPath (physicalCall c).focus codes (p.map Subtype.val) := by
  induction codes generalizing c p with
  | nil => cases p <;> simp_all [PathCode,PhysicalPath]
  | cons bz cs ih =>
    obtain ⟨b,z⟩ := bz
    cases p with
    | nil => exact (False.elim hp)
    | cons a p =>
      have h := ih (nextCall (c,a)) p hp.2
      rw [physical_focus_step hw (c,a)] at h
      exact ⟨hp.1,h⟩

/-- The compact shape determines the three physical paths across all
hosts. Hence a fixed finite code has a fixed positive-edge event before
we average over the random handoff graph. -/
def PhysicalDecodes {v₀ a b c : Nat} (S : Skeleton v₀ a b c) (roots : Fin 4 → Finset Edge)
    (labels : Fin (a+b+c) → Nat) (stem left right : List Offer) : Prop :=
  let l := roots S.1
  let r := roots S.2.1
  PhysicalPath l (makeSegment S.2.2.1 labels 0 a (by omega)) stem ∧
    PhysicalPath (focusAfter l stem) (makeSegment S.2.2.1 labels a b (by omega)) left ∧
    PhysicalPath (focusAfter r stem) (makeSegment S.2.2.1 labels (a+b) c (by omega)) right

theorem physical_decode_unique {v₀ a b c : Nat} (S : Skeleton v₀ a b c)
    (roots : Fin 4 → Finset Edge) (labels : Fin (a+b+c) → Nat)
    (p l r p' l' r' : List Offer)
    (h : PhysicalDecodes S roots labels p l r)
    (h' : PhysicalDecodes S roots labels p' l' r') : (p,l,r) = (p',l',r') := by
  unfold PhysicalDecodes at h h'
  have hp := physical_path_unique _ _ _ _ h.1 h'.1
  subst p'
  have hl := physical_path_unique _ _ _ _ h.2.1 h'.2.1
  have hr := physical_path_unique _ _ _ _ h.2.2 h'.2.2
  simp [hl,hr]

theorem actual_decode_erases {v₀ a b c : Nat} (hw : ∀ T ∈ os, Eligible g T)
    (S : Skeleton v₀ a b c) (root : Fin 4 → Root)
    (focus : Root → Finset (HostEdge g)) (labels : Fin (a+b+c) → Nat)
    (p l r : List (OfferType os))
    (h : Decodes (L:=L) S root focus labels p l r) :
    PhysicalDecodes S (fun i => physicalFocus (focus (root i))) labels
      (p.map Subtype.val) (l.map Subtype.val) (r.map Subtype.val) := by
  have h1 := code_erases_to_physical hw _ _ _ h.1
  have h2 := code_erases_to_physical hw _ _ _ h.2.1
  have h3 := code_erases_to_physical hw _ _ _ h.2.2
  rw [physical_follow] at h2 h3
  · exact ⟨h1,h2,h3⟩
  · exact hw
  · exact hw

/-- A host-independent positive support corresponding to a decoded
pair of physical paths and the marked extra edge. -/
def support (seed : Finset Edge) (paths : List Offer) (z y : Nat) : Finset Edge :=
  seed ∪ paths.toFinset.biUnion faceEdges ∪ {edge z y}

theorem support_sits_in_host (hw : ∀ T ∈ os, Eligible g T)
    (seed : Finset Edge) (hs : seed ⊆ g.toFinset)
    (paths : List (OfferType os)) (z y : Nat) (hex : edge z y ∈ g.toFinset) :
    support seed (paths.map Subtype.val) z y ⊆ g.toFinset := by
  intro e he
  rcases Finset.mem_union.mp he with hl | hr
  · rcases Finset.mem_union.mp hl with h | h
    · exact hs h
    · obtain ⟨T,hT,hf⟩ := Finset.mem_biUnion.mp h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT)
      exact List.mem_toFinset.mpr
        (eligible_iff_edges.mp (hw a.1 (List.mem_toFinset.mp a.2)) e (List.mem_toFinset.mp hf))
  · exact (Finset.mem_singleton.mp hr).symm ▸ hex

theorem closed_support_count
    (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L → Prop)
    {rev : List (Event (CanonicalDefect.Op Root g os L))} {q : CanonicalDefect.Op Root g os L}
    (G : Chronological.ExtraAt (CanonicalDefect.spec hinit roots) rev q)
    (seed : Finset Edge) (hSeed : G.before.state.data.seed = seed)
    (paths : List (OfferType os)) (hCurrent : q.1.2 ∈ paths)
    (m : ℕ) (old : Fin m → CanonicalDefect.Op Root g os L)
    (hInj : Function.Injective old)
    (hEntry : ∀ i, .enter (old i) ∈ rev) (hRead : ∀ i, old i ∈ words rev)
    (hOld : ∀ i, (old i).1.2 ∈ paths) :
    seed.card+2*(m+1)+1 ≤ (support seed (paths.map Subtype.val) G.z G.y).card := by
  classical
  obtain ⟨labels,par,_,_,hPhysical,_,hCard⟩ :=
    RegisteredSupport.selected_defect_scaffold (CanonicalDefect.spec hinit roots) G m old hInj hEntry hRead
  rw [hSeed] at hCard
  rw [← hCard]
  have includeFace {e : Edge} {T : OfferType os}
      (hT : T ∈ paths) (hE : e ∈ faceEdges T.1) :
      e ∈ support seed (paths.map Subtype.val) G.z G.y := Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨T.1,List.mem_toFinset.mpr (List.mem_map.mpr ⟨T,hT,rfl⟩),hE⟩))
  have hNew (x : Nat) (hm : x ∈ faceVerts q.1.2.1) (hn : G.z ≠ x) :
      edge G.z x ∈ support seed (paths.map Subtype.val) G.z G.y := by
    apply includeFace hCurrent
    apply edge_mem_faceEdges_iff.mpr
    refine ⟨?_,hm,hn⟩
    change G.z ∈ faceVerts ((CanonicalDefect.spec hinit roots).kind q)
    rw [G.vertices]
    simp
  apply Finset.card_le_card
  intro e he
  rcases Finset.mem_union.mp he with hl | hr
  · rcases Finset.mem_union.mp hl with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp h
      apply includeFace (hOld i)
      apply edge_mem_faceEdges_iff.mpr
      change _ ∈ faceVerts ((CanonicalDefect.spec hinit roots).kind (old i)) ∧
        _ ∈ faceVerts ((CanonicalDefect.spec hinit roots).kind (old i)) ∧ _
      rw [hPhysical i]
      refine ⟨by simp,by cases b <;> simp,?_⟩
      intro hEq
      change labels i = par i b at hEq
      have hC := faceVerts_card ((CanonicalDefect.spec hinit roots).kind (old i))
      rw [hPhysical i,hEq] at hC
      cases b
      · have hs : ({par i false,par i true,par i false} : Finset Nat).card ≤ 2 := by
          calc
            _ = ({par i true,par i false} : Finset Nat).card := by
              congr 1; ext x; simp
            _ ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        omega
      · have hs : ({par i false,par i true,par i true} : Finset Nat).card ≤ 2 := by
          calc
            _ = ({par i false,par i true} : Finset Nat).card := by simp
            _ ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        omega
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · apply hNew _ _ G.za
      change G.a ∈ faceVerts ((CanonicalDefect.spec hinit roots).kind q)
      rw [G.vertices]; simp
    · apply hNew _ _ G.zb
      change G.b ∈ faceVerts ((CanonicalDefect.spec hinit roots).kind q)
      rw [G.vertices]; simp
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

end
end JSP960.BookSingleSurvival.HostFreeShape


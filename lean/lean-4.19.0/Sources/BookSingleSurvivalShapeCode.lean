module

public import BookSingleSurvivalLayoutCharge
@[expose] public section

/-! # A new birth has only one bit of nonlabelled choice

Given a fresh label and the pivot choice (one or two candidate
resources), the next physical triangle is unique. The resulting
finite encoding charges two roots, one bit per clock, and one old
endpoint for the extra edge, not an arbitrary pair of host vertices.
-/
namespace JSP960.BookSingleSurvival.ShapeCode

open TerminalInvariants RemovalProcess Catalog Visits
open ScaffoldClosure PathLayout LayoutDegrees JSP960.BookJointSurvival
open scoped List
universe u
noncomputable section

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _

def pivotChoice (f : Finset Edge) (b : Bool) : Option Edge :=
  f.toList[b.toNat]?

theorem pivotChoice_exists {f : Finset Edge} (hf : f.card ≤ 2) {e : Edge} (he : e ∈ f) :
    ∃ b : Bool, pivotChoice f b = some e := by
  obtain ⟨i,hi,hval⟩ := List.getElem_of_mem (Finset.mem_toList.mpr he)
  have hb : i = 0 ∨ i = 1 := by
    have hN := (show f.toList.length = f.card from Finset.length_toList f)
    omega
  rcases hb with rfl | rfl
  · exact ⟨false,by simpa [pivotChoice,List.getElem?_eq_getElem hi] using hval⟩
  · exact ⟨true,by simpa [pivotChoice,List.getElem?_eq_getElem hi] using hval⟩

def CandidateCode (c : Call Root g os L) (b : Bool) (z : Nat) (a : OfferType os) : Prop :=
  ∃ x y, pivotChoice (physicalCall c).focus b = some (edge x y) ∧
    faceVerts a.1 = {x,y,z}

theorem code_of_bornOver (c : Call Root g os L) (a : OfferType os) (z : Nat)
    (hCard : (physicalCall c).focus.card ≤ 2) (hBorn : BornOver (c,a) z) :
    ∃ b, CandidateCode c b z a := by
  obtain ⟨x,y,he,hV⟩ := hBorn
  obtain ⟨b,hb⟩ := pivotChoice_exists hCard he
  exact ⟨b,x,y,hb,hV⟩

theorem candidate_from_code_unique (c : Call Root g os L) (b : Bool) (z : Nat)
    (a a' : OfferType os) (h : CandidateCode c b z a) (h' : CandidateCode c b z a') :
    a = a' := by
  obtain ⟨x,y,he,hV⟩ := h
  obtain ⟨x',y',he',hV'⟩ := h'
  apply Subtype.ext
  apply offer_eq_of_verts_eq
  rw [hV,hV']
  rcases edge_eq_iff.mp (Option.some.inj (he.symm.trans he')) with h | h
  · simp [h.1,h.2]
  · rw [h.1,h.2]
    exact Finset.insert_comm _ _ _

def PathCode (c : Call Root g os L) : List (Bool × Nat) → List (OfferType os) → Prop
  | [], [] => True
  | (b,z)::codes, a::as => CandidateCode c b z a ∧ PathCode (nextCall (c,a)) codes as
  | _, _ => False

theorem path_code_unique (c : Call Root g os L) (C : List (Bool × Nat))
    (p q : List (OfferType os)) (hp : PathCode c C p) (hq : PathCode c C q) :
    p = q := by
  induction C generalizing c p q with
  | nil => cases p <;> cases q <;> simp_all [PathCode]
  | cons h ts ih =>
    obtain ⟨b,z⟩ := h
    cases p with
    | nil => exact (False.elim hp)
    | cons a as =>
      cases q with
      | nil => exact (False.elim hq)
      | cons a' as' =>
        have he := candidate_from_code_unique c b z a a' hp.1 hq.1
        subst a'
        exact congrArg (List.cons a) (ih (nextCall (c,a)) as as' hp.2 hq.2)

theorem path_code_from_births (c : Call Root g os L)
    (p : List (OfferType os)) (z : Address Root g os L → Nat)
    (h : ∀ q ∈ ancestryAddresses c p,
      (physicalCall q.1).focus.card ≤ 2 ∧ BornOver q (z q)) :
    ∃ code : List (Bool × Nat),
      PathCode c code p ∧ code.map Prod.snd = (ancestryAddresses c p).map z := by
  induction p generalizing c with
  | nil => exact ⟨[],trivial,rfl⟩
  | cons a p ih =>
    have h0 := h (c,a) List.mem_cons_self
    obtain ⟨b,hb⟩ := code_of_bornOver c a (z (c,a)) h0.1 h0.2
    obtain ⟨cs,hc,hMap⟩ := ih (nextCall (c,a))
      (fun q hq => h q (List.mem_cons_of_mem _ hq))
    exact ⟨(b,z (c,a))::cs,⟨hb,hc⟩,by simp [ancestryAddresses,hMap]⟩

/-- With lengths fixed, the lower-bound sum has a finite shape
alphabet; labels are enumerated separately against the spread bound. -/
abbrev Skeleton (v₀ a b c : Nat) :=
  Fin 4 × Fin 4 × (Fin (a+b+c) → Bool) × Fin (v₀+a+b+c)

theorem skeleton_card (v₀ a b c : Nat) :
    Fintype.card (Skeleton v₀ a b c) = 16 * 2^(a+b+c) * (v₀+a+b+c) := by
  simp [Skeleton]
  ring

def makeSegment {k : Nat} (bits : Fin k → Bool) (labels : Fin k → Nat)
    (offset m : Nat) (h : offset+m ≤ k) : List (Bool × Nat) :=
  List.ofFn (fun i : Fin m =>
    let j : Fin k := ⟨offset+i.1, by omega⟩
    (bits j,labels j))

/-- Shared stem and then both nonoverlapping arms are decoded from
one common label list. No independent choice is made for the duplicate
part of the two clock paths. -/
def Decodes {v₀ a b c : Nat}
    (S : Skeleton v₀ a b c) (root : Fin 4 → Root)
    (focus : Root → Finset (HostEdge g)) (labels : Fin (a+b+c) → Nat)
    (stem left right : List (OfferType os)) : Prop :=
  let l := rootCall (L:=L) (root S.1) (focus (root S.1))
  let r := rootCall (L:=L) (root S.2.1) (focus (root S.2.1))
  PathCode l (makeSegment S.2.2.1 labels 0 a (by omega)) stem ∧
    PathCode (follow l stem) (makeSegment S.2.2.1 labels a b (by omega)) left ∧
    PathCode (follow r stem) (makeSegment S.2.2.1 labels (a+b) c (by omega)) right

theorem decode_unique {v₀ a b c : Nat}
    (S : Skeleton v₀ a b c) (root : Fin 4 → Root)
    (focus : Root → Finset (HostEdge g)) (labels : Fin (a+b+c) → Nat)
    (p l r p' l' r' : List (OfferType os))
    (h : Decodes (L:=L) S root focus labels p l r)
    (h' : Decodes (L:=L) S root focus labels p' l' r') :
    (p,l,r) = (p',l',r') := by
  unfold Decodes at h h'
  have hp : p = p' := path_code_unique _ _ _ _ h.1 h'.1
  subst p'
  have hl : l = l' := path_code_unique _ _ _ _ h.2.1 h'.2.1
  have hr : r = r' := path_code_unique _ _ _ _ h.2.2 h'.2.2
  simp [hl,hr]

theorem path_code_length (c : Call Root g os L)
    (code : List (Bool × Nat)) (path : List (OfferType os))
    (h : PathCode c code path) : code.length = path.length := by
  induction code generalizing c path with
  | nil => cases path <;> simp_all [PathCode]
  | cons B code ih =>
    cases path with
    | nil => exact (False.elim h)
    | cons a p =>
      obtain ⟨b,z⟩ := B
      have hh := ih (nextCall (c,a)) p h.2
      simp [hh]

theorem label_and_pivot_count (n v₀ a b c : Nat) :
    Fintype.card (Skeleton v₀ a b c × (Fin (a+b+c) → Fin n)) =
      16 * (2*n)^(a+b+c) * (v₀+a+b+c) := by
  rw [Fintype.card_prod,skeleton_card]
  simp [mul_pow]
  ring

private def packCodes (x y z : List (Bool × Nat))
    (i : Fin (x.length+y.length+z.length)) : Bool × Nat :=
  (x++y++z)[i.1]'(by simpa only [List.length_append] using i.2)

private theorem packSegments (x y z : List (Bool × Nat)) :
    let bits := fun i => (packCodes x y z i).1
    let labels := fun i => (packCodes x y z i).2
    makeSegment bits labels 0 x.length (by omega) = x ∧
      makeSegment bits labels x.length y.length (by omega) = y ∧
      makeSegment bits labels (x.length+y.length) z.length (by omega) = z := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply List.ext_getElem (by simp [makeSegment])
    intro i hi hj
    simp only [makeSegment,List.getElem_ofFn,packCodes,zero_add,Prod.mk.eta]
    rw [List.getElem_append_left (by simpa only [List.length_append] using
      (lt_of_lt_of_le hj (Nat.le_add_right x.length y.length))),List.getElem_append_left hj]
  · apply List.ext_getElem (by simp [makeSegment])
    intro i hi hj
    simp only [makeSegment,List.getElem_ofFn,packCodes,Prod.mk.eta]
    rw [List.getElem_append_left (by simpa only [List.length_append] using Nat.add_lt_add_left hj x.length),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
  · apply List.ext_getElem (by simp [makeSegment])
    intro i hi hj
    simp only [makeSegment,List.getElem_ofFn,packCodes,Prod.mk.eta]
    rw [List.getElem_append_right (by simpa only [List.length_append] using Nat.le_add_right (x.length+y.length) i)]
    simp [List.length_append]

/-- These concrete encodings are exhaustive for legal paths whose
chosen birth type and bit witnesses are supplied; this is not merely a
cardinality of an abstract proposed alphabet. -/
theorem encode_three_codes {v₀ a b c : Nat} (root : Fin 4 → Root)
    (focus : Root → Finset (HostEdge g)) (l r : Fin 4)
    (x y z : List (Bool × Nat))
    (p q w : List (OfferType os))
    (ha : x.length = a) (hb : y.length = b) (hc : z.length = c)
    (other : Fin (v₀+a+b+c))
    (hx : PathCode (rootCall (L:=L) (root l) (focus (root l))) x p)
    (hy : PathCode (follow (rootCall (L:=L) (root l) (focus (root l))) p) y q)
    (hz : PathCode (follow (rootCall (L:=L) (root r) (focus (root r))) p) z w) :
    ∃ (S : Skeleton v₀ a b c) (labels : Fin (a+b+c) → Nat),
      S.1 = l ∧ S.2.1 = r ∧ S.2.2.2 = other ∧
        Decodes (L:=L) S root focus labels p q w := by
  subst a b c
  let bits := fun i => (packCodes x y z i).1
  let labels := fun i => (packCodes x y z i).2
  obtain ⟨hX,hY,hZ⟩ := packSegments x y z
  refine ⟨(l,r,bits,other),labels,rfl,rfl,rfl,?_⟩
  change PathCode _ (makeSegment bits labels 0 x.length _) p ∧
    PathCode _ (makeSegment bits labels x.length y.length _) q ∧
    PathCode _ (makeSegment bits labels (x.length+y.length) z.length _) w
  rw [hX,hY,hZ]
  exact ⟨hx,hy,hz⟩

end
end JSP960.BookSingleSurvival.ShapeCode


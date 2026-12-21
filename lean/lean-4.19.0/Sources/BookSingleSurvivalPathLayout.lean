module

public import BookSingleSurvivalWitnessTilt
public import BookSingleSurvivalDefectPaths
@[expose] public section

/-!
# A two-endpoint witness has three nonoverlapping priority segments

For different roots the stem is empty. For the same root it is exactly
the common initial word. Clocks are listed backwards inside each
geometric segment, so decreasing priorities along a queried path
become the increasing chambers used by the timing law.
-/
namespace JSP960.BookSingleSurvival.PathLayout
open MeasureTheory Set
open TerminalInvariants RemovalProcess Catalog Visits SeedAndAncestors
open PathProjection SelectedChildren CompetitionCones OffPathTiming
open scoped List
universe u
noncomputable section

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _

def addressAt (c : Call Root g os L) (p : List (OfferType os)) (i : Fin p.length) :
    Address Root g os L :=
  (follow c (p.take i.1),p[i.1])

theorem ancestry_length (c : Call Root g os L) (p : List (OfferType os)) :
    (ancestryAddresses c p).length = p.length := by
  induction p generalizing c with
  | nil => rfl
  | cons T p ih => simp [ancestryAddresses,ih]

theorem ancestry_addressAt (c : Call Root g os L) (p : List (OfferType os)) (i : Fin p.length) :
    (ancestryAddresses c p)[i.1]'(by rw [ancestry_length]; exact i.2) = addressAt c p i := by
  induction p generalizing c with
  | nil => exact (Nat.not_lt_zero i.1 i.2).elim
  | cons T p ih =>
    obtain ⟨k,hk⟩ := i
    cases k with
    | zero => rfl
    | succ k =>
      have hkp : k < p.length := Nat.lt_of_succ_lt_succ hk
      exact ih (nextCall (c,T)) ⟨k,hkp⟩

theorem addressAt_root (c : Call Root g os L) (p : List (OfferType os)) (i : Fin p.length) :
    (addressAt c p i).1.root = c.root := follow_root _ _

theorem addressAt_word (r : Root) (f : Finset (HostEdge g)) (p : List (OfferType os))
    (hp : p.length ≤ L + 1) (i : Fin p.length) :
    word (addressAt (rootCall (L:=L) r f) p i) = p.take (i.1+1) := by
  have hCap : (p.take i.1).length ≤ L := by
    rw [List.length_take]
    have := i.2
    omega
  rw [addressAt,word_on_path _ _ _ hCap,List.take_add_one]
  simp

theorem addressAt_word_length (r : Root) (f : Finset (HostEdge g)) (p : List (OfferType os))
    (hp : p.length ≤ L + 1) (i : Fin p.length) :
    (word (addressAt (rootCall (L:=L) r f) p i)).length = i.1+1 := by
  rw [addressAt_word r f p hp,List.length_take]
  exact min_eq_left (by omega : i.1+1 ≤ p.length)

theorem addressAt_order (c : Call Root g os L) (p : List (OfferType os))
    (get : Address Root g os L → ℝ) (t : ℝ) (hd : decreases get c t p)
    (i j : Fin p.length) (hij : i < j) :
    get (addressAt c p j) < get (addressAt c p i) := by
  have hp := List.pairwise_iff_getElem.mp (decreases_pairwise get c t p hd)
    i.1 j.1 (by rw [ancestry_length]; exact i.2) (by rw [ancestry_length]; exact j.2) hij
  rwa [ancestry_addressAt c p i,ancestry_addressAt c p j] at hp

/-- The static lengths and common-prefix certificate for two retained
paths; only the same-root case can admit a nonempty stem. -/
structure Layout (Root : Type u) (os : List Offer) (L : Nat) where
  r : Root
  s : Root
  stem : List (OfferType os)
  left : List (OfferType os)
  right : List (OfferType os)
  hRoots : r ≠ s → stem = []
  hMax : r = s → ∀ path, path <+: stem++left → path <+: stem++right →
    path <+: stem
  hLeft : (stem++left).length ≤ L+1
  hRight : (stem++right).length ≤ L+1

def Layout.lenStem (X : Layout Root os L) := X.stem.length
def Layout.lenLeft (X : Layout Root os L) := X.left.length
def Layout.lenRight (X : Layout Root os L) := X.right.length

def make_same (r : Root) (a b : List (OfferType os)) (ha : a.length ≤ L+1)
    (hb : b.length ≤ L+1) : Layout Root os L := by
  let stem := commonStem a b
  have hh : stem <+: a ∧ stem <+: b := (commonStem_spec a b stem).mp (by change stem <+: stem; exact ⟨[],by simp⟩)
  let x := Classical.choose hh.1
  let y := Classical.choose hh.2
  have hx : stem++x = a := Classical.choose_spec hh.1
  have hy : stem++y = b := Classical.choose_spec hh.2
  exact ⟨r,r,stem,x,y,fun h => (h rfl).elim,
    fun _ p hp hq => (commonStem_spec a b p).mpr ⟨hx ▸ hp,hy ▸ hq⟩,
    hx.symm ▸ ha,hy.symm ▸ hb⟩

def make_disjoint (r s : Root) (hne : r ≠ s) (a b : List (OfferType os))
    (ha : a.length ≤ L+1) (hb : b.length ≤ L+1) : Layout Root os L :=
  ⟨r,s,[],a,b,fun _ => rfl,fun h => (hne h).elim,ha,hb⟩

def Layout.leftIndex (X : Layout Root os L) (i : Fin X.lenLeft) :
    Fin (X.stem++X.left).length :=
  ⟨X.lenStem+i.rev.1,by rw [List.length_append]; exact Nat.add_lt_add_left i.rev.2 _⟩

def Layout.rightIndex (X : Layout Root os L) (i : Fin X.lenRight) :
    Fin (X.stem++X.right).length :=
  ⟨X.lenStem+i.rev.1,by rw [List.length_append]; exact Nat.add_lt_add_left i.rev.2 _⟩

def Layout.clock (X : Layout Root os L) (focus : Root → Finset (HostEdge g)) :
    Slots X.lenStem X.lenLeft X.lenRight → Address Root g os L
  | .inl (.inl i) => addressAt (rootCall X.r (focus X.r)) X.stem i.rev
  | .inl (.inr i) => addressAt (rootCall X.r (focus X.r)) (X.stem++X.left) (X.leftIndex i)
  | .inr i => addressAt (rootCall X.s (focus X.s)) (X.stem++X.right) (X.rightIndex i)

theorem Layout.clock_selected (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (i : Slots X.lenStem X.lenLeft X.lenRight) :
    selected X.r X.s (X.stem++X.left) (X.stem++X.right) (X.clock focus i).1.root
      (word (X.clock focus i)) := by
  have hSt : X.stem.length ≤ L+1 := by
    have h := X.hLeft
    rw [List.length_append] at h
    omega
  rcases i with (i|i) | i
  · simp only [Layout.clock]
    rw [addressAt_root (rootCall X.r (focus X.r)) X.stem i.rev,
      addressAt_word X.r (focus X.r) X.stem hSt i.rev]
    refine ⟨?_,Or.inl ⟨rfl,(List.take_prefix ..).trans (List.prefix_append ..)⟩⟩
    intro hz
    have hLen := congrArg List.length hz
    have hi : i.rev.1 < X.stem.length := i.rev.2
    rw [List.length_take,List.length_nil,min_eq_left (by omega : i.rev.1+1 ≤ X.stem.length)] at hLen
    omega
  · simp only [Layout.clock,addressAt_root,addressAt_word _ _ _ X.hLeft]
    refine ⟨?_,Or.inl ⟨rfl,List.take_prefix ..⟩⟩
    intro hz
    have hLen := congrArg List.length hz
    rw [List.length_take,List.length_nil,min_eq_left
      (show (X.leftIndex i).1+1 ≤ (X.stem++X.left).length from (X.leftIndex i).2)] at hLen
    omega
  · simp only [Layout.clock,addressAt_root,addressAt_word _ _ _ X.hRight]
    refine ⟨?_,Or.inr ⟨rfl,List.take_prefix ..⟩⟩
    intro hz
    have hLen := congrArg List.length hz
    rw [List.length_take,List.length_nil,min_eq_left
      (show (X.rightIndex i).1+1 ≤ (X.stem++X.right).length from (X.rightIndex i).2)] at hLen
    omega

private theorem Layout.stem_cap (X : Layout Root os L) : X.stem.length ≤ L+1 := by
  have hh := X.hLeft
  rw [List.length_append] at hh
  omega

theorem Layout.clock_injective (X : Layout Root os L) (focus : Root → Finset (HostEdge g)) :
    Function.Injective (X.clock focus) := by
  have hS (i : Fin X.lenStem) :
      (word (X.clock focus (.inl (.inl i)))).length = i.rev.1 + 1 :=
    addressAt_word_length _ _ _ X.stem_cap _
  have hL (i : Fin X.lenLeft) :
      (word (X.clock focus (.inl (.inr i)))).length = X.lenStem + i.rev.1 + 1 :=
    addressAt_word_length _ _ _ X.hLeft _
  have hR (i : Fin X.lenRight) :
      (word (X.clock focus (.inr i))).length = X.lenStem + i.rev.1 + 1 :=
    addressAt_word_length _ _ _ X.hRight _
  have hLR (i : Fin X.lenLeft) (j : Fin X.lenRight) :
      X.clock focus (.inl (.inr i)) ≠ X.clock focus (.inr j) := by
    intro hEq
    have htag := congrArg (fun o : Address Root g os L => o.1.root) hEq
    simp only [Layout.clock,addressAt_root] at htag
    have hWord := congrArg word hEq
    have hl : word (X.clock focus (.inl (.inr i))) <+: X.stem ++ X.left := by
      rw [Layout.clock,addressAt_word _ _ _ X.hLeft]
      exact List.take_prefix ..
    have hr : word (X.clock focus (.inr j)) <+: X.stem ++ X.right := by
      rw [Layout.clock,addressAt_word _ _ _ X.hRight]
      exact List.take_prefix ..
    have hP := (X.hMax htag _ hl (hWord.symm ▸ hr)).length_le
    rw [hL] at hP
    have hd : X.lenStem = X.stem.length := rfl
    omega
  intro a b h
  have hh : (word (X.clock focus a)).length = (word (X.clock focus b)).length :=
    congrArg (fun o : Address Root g os L => (word o).length) h
  rcases a with (i|i)|i <;> rcases b with (j|j)|j
  · rw [hS,hS] at hh
    have hv : i.rev = j.rev := Fin.ext (by omega)
    simp [show i = j from Fin.rev_injective hv]
  · rw [hS,hL] at hh
    have hi := i.rev.2
    omega
  · rw [hS,hR] at hh
    have hi := i.rev.2
    omega
  · rw [hL,hS] at hh
    have hj := j.rev.2
    omega
  · rw [hL,hL] at hh
    have hv : i.rev = j.rev := Fin.ext (by omega)
    simpa using hv
  · exact (hLR i j h).elim
  · rw [hR,hS] at hh
    have hj := j.rev.2
    omega
  · exact (hLR j i h.symm).elim
  · rw [hR,hR] at hh
    have hv : i.rev = j.rev := Fin.ext (by omega)
    simpa using hv

theorem decreases_prefix_append (c : Call Root g os L) (p q : List (OfferType os))
    (t : ℝ) (get : Address Root g os L → ℝ) (h : decreases get c t (p++q)) :
    decreases get c t p := by
  induction p generalizing c t with
  | nil => exact True.intro
  | cons a p ih =>
    exact ⟨h.1,ih (nextCall (c,a)) (get (c,a)) h.2⟩

/-- The three list coordinates are reversed within segments, as the
weighted chamber measure is formulated in increasing time order. -/
theorem Layout.in_orders (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (get : Address Root g os L → ℝ) (t u : ℝ)
    (hl : decreases get (rootCall X.r (focus X.r)) t (X.stem++X.left))
    (hr : decreases get (rootCall X.s (focus X.s)) u (X.stem++X.right)) :
    threePick (fun j => get (X.clock focus j)) ∈ threeOrders X.lenStem X.lenLeft X.lenRight := by
  change (StrictMono (fun i : Fin X.lenStem => get (X.clock focus (.inl (.inl i)))) ∧
      StrictMono (fun i : Fin X.lenLeft => get (X.clock focus (.inl (.inr i))))) ∧
    StrictMono (fun i : Fin X.lenRight => get (X.clock focus (.inr i)))
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j hij
    exact addressAt_order _ _ get t (decreases_prefix_append _ X.stem X.left _ _ hl)
      _ _ (Fin.rev_lt_rev.mpr hij)
  · intro i j hij
    apply addressAt_order _ _ get t hl
    change X.lenStem+j.rev.1 < X.lenStem+i.rev.1
    exact Nat.add_lt_add_left (Fin.rev_lt_rev.mpr hij) _
  · intro i j hij
    apply addressAt_order _ _ get u hr
    change X.lenStem+j.rev.1 < X.lenStem+i.rev.1
    exact Nat.add_lt_add_left (Fin.rev_lt_rev.mpr hij) _

end
end JSP960.BookSingleSurvival.PathLayout

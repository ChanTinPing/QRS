import Std

/-!
# Maximum terminal codegree: the finite deterministic layer

This file contains only graph/book bookkeeping and a finite second-moment
inequality. No random triangle-removal estimates are assumed or proved here.
-/

namespace JSP960.Codegree

/-- An unordered edge, represented by either orientation of its endpoints. -/
def SameEdge {V : Type} (x y u v : V) : Prop :=
  (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- An ordered choice of the anchor and tip classes of a book. -/
structure Book (V : Type) where
  anchors : V → Prop
  tips : V → Prop
  separate : ∀ x, anchors x → tips x → False

/-- Membership in the unordered set of required edges of a book. -/
def Book.spoke {V : Type} (B : Book V) (x y : V) : Prop :=
  (B.anchors x ∧ B.tips y) ∨ (B.anchors y ∧ B.tips x)

/-- The two possible contributions to the shared edges of two books. They
are precisely the same-role term and the reversed-role term. -/
theorem common_spoke_roles {V : Type} (B C : Book V) {x y : V}
    (hx : B.anchors x) (hy : B.tips y) :
    (B.spoke x y ∧ C.spoke x y) ↔
      ((B.anchors x ∧ C.anchors x) ∧ (B.tips y ∧ C.tips y)) ∨
      ((B.anchors x ∧ C.tips x) ∧ (B.tips y ∧ C.anchors y)) := by
  constructor
  · intro h
    rcases h.2 with hC | hC
    · exact Or.inl ⟨⟨hx, hC.1⟩, ⟨hy, hC.2⟩⟩
    · exact Or.inr ⟨⟨hx, hC.2⟩, ⟨hy, hC.1⟩⟩
  · intro h
    rcases h with h | h
    · exact ⟨Or.inl ⟨hx, hy⟩, Or.inl ⟨h.1.2, h.2.2⟩⟩
    · exact ⟨Or.inl ⟨hx, hy⟩, Or.inr ⟨h.2.2, h.1.2⟩⟩

/-- The two shared-edge classes are disjoint; there is no double count. -/
theorem common_spoke_classes_disjoint {V : Type} (B C : Book V) {x y : V}
    (hSame : (B.anchors x ∧ C.anchors x) ∧ (B.tips y ∧ C.tips y))
    (hReverse : (B.anchors x ∧ C.tips x) ∧ (B.tips y ∧ C.anchors y)) :
    False :=
  C.separate x hSame.1.2 hReverse.1.2

/-- An unordered edge does not identify two distinct oriented anchor-tip
pairs within a book; the reversed orientation is excluded by disjointness. -/
theorem spoke_orientation_unique {V : Type} (B : Book V) {x y u v : V}
    (hx : B.anchors x) (hv : B.tips v)
    (hEdge : SameEdge x y u v) :
    x = u ∧ y = v := by
  rcases hEdge with h | h
  · exact h
  · exact (B.separate x hx (h.1.symm ▸ hv)).elim

/-- Every vertex of an intersection of two books lies in exactly one of
the four role intersections. Pairwise disjointness follows from
`Book.separate`; the displayed union identity is useful on its own. -/
theorem common_vertex_roles {V : Type} (B C : Book V) (x : V) :
    ((B.anchors x ∨ B.tips x) ∧ (C.anchors x ∨ C.tips x)) ↔
      (B.anchors x ∧ C.anchors x) ∨ (B.anchors x ∧ C.tips x) ∨
      (B.tips x ∧ C.anchors x) ∨ (B.tips x ∧ C.tips x) := by
  constructor
  · intro h
    rcases h.1 with hb | hb <;> rcases h.2 with hc | hc
    · exact Or.inl ⟨hb, hc⟩
    · exact Or.inr (Or.inl ⟨hb, hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hb, hc⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hb, hc⟩))
  · intro h
    rcases h with h | h | h | h
    · exact ⟨Or.inl h.1, Or.inl h.2⟩
    · exact ⟨Or.inl h.1, Or.inr h.2⟩
    · exact ⟨Or.inr h.1, Or.inl h.2⟩
    · exact ⟨Or.inr h.1, Or.inr h.2⟩

/-- The list gives a finite uniform sample space, possibly with repeated
entries to encode integer weights. -/
def firstSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + firstSum xs

def squareSum : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + squareSum xs

def positiveCount : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = 0 then 0 else 1) + positiveCount xs

private theorem two_mul_le_add_sq (a b : Nat) :
    a * b + a * b ≤ a * a + b * b := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add]
    have hc : a * d = d * a := Nat.mul_comm _ _
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add]
    have hc : b * d = d * b := Nat.mul_comm _ _
    omega

private theorem cross_bound (a : Nat) (xs : List Nat) :
    firstSum xs * a + firstSum xs * a ≤
      positiveCount xs * (a * a) + squareSum xs := by
  induction xs with
  | nil => simp [firstSum, squareSum, positiveCount]
  | cons x xs ih =>
    by_cases hx : x = 0
    · simpa [firstSum, squareSum, positiveCount, hx] using ih
    · have hh := two_mul_le_add_sq x a
      simp only [firstSum, squareSum, positiveCount, if_neg hx,
        Nat.add_mul, Nat.one_mul]
      omega

/-- Exact finite second-moment bound. If (N) is the number of samples,
then dividing by (N^2) gives ((mathbb E X)^2 le
mathbb P(X>0),mathbb E X^2). -/
theorem second_moment (xs : List Nat) :
    firstSum xs * firstSum xs ≤ positiveCount xs * squareSum xs := by
  induction xs with
  | nil => simp [firstSum, squareSum, positiveCount]
  | cons x xs ih =>
    by_cases hx : x = 0
    · simpa [firstSum, squareSum, positiveCount, hx] using ih
    · have hh := cross_bound x xs
      have hcomm : x * firstSum xs = firstSum xs * x := Nat.mul_comm _ _
      simp only [firstSum, squareSum, positiveCount, if_neg hx,
        Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega

/-- Cross-multiplied conditional threshold. The actual expected book-count
lower bound and two-book upper bound belong to the probability argument,
not to this finite statement. -/
theorem second_moment_of_bounds (xs : List Nat) {L U : Nat}
    (hFirst : L ≤ firstSum xs) (hSecond : squareSum xs ≤ U) :
    L * L ≤ positiveCount xs * U :=
  calc
    L * L ≤ firstSum xs * firstSum xs := Nat.mul_le_mul hFirst hFirst
    _ ≤ positiveCount xs * squareSum xs := second_moment xs
    _ ≤ positiveCount xs * U := Nat.mul_le_mul_left _ hSecond

end JSP960.Codegree

namespace JSP960.Codegree

/-- Ordered pairs, in which the first coordinate is the anchor. -/
def orientedPairs {V : Type} (xs ys : List V) : List (V × V) :=
  xs.flatMap (fun x => ys.map (fun y => (x, y)))

private theorem countP_or_of_disjoint {V : Type} (xs : List V) (f g : V → Bool)
    (h : ∀ x, f x = true → g x = true → False) :
    xs.countP (fun x => f x || g x) = xs.countP f + xs.countP g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hf : f x <;> cases hg : g x
    · simpa [List.countP_cons, hf, hg] using ih
    · simp only [List.countP_cons, hf, hg, Bool.false_or, Bool.false_eq_true,
        if_false, if_true, Nat.add_zero]
      omega
    · simp only [List.countP_cons, hf, hg, Bool.true_or, Bool.false_eq_true,
        if_false, if_true, Nat.add_zero]
      omega
    · exact (h x hf hg).elim

private theorem countP_orientedPairs {V : Type} (xs ys : List V) (f g : V → Bool) :
    (orientedPairs xs ys).countP (fun z => f z.1 && g z.2) =
      xs.countP f * ys.countP g := by
  induction xs with
  | nil => simp [orientedPairs]
  | cons x xs ih =>
    simp only [orientedPairs, List.flatMap_cons, List.countP_append, List.countP_map,
      Function.comp_def] at ih ⊢
    rw [ih, List.countP_cons]
    cases h : f x <;> simp [h, Nat.add_mul, Nat.add_comm]

/-- If the two first-book role lists have no repetition and are disjoint,
the left side counts distinct unordered common spokes; orientation
uniqueness is checked separately above. The right side is exactly
`t * ell + u * v`, including reversed anchor-tip roles. -/
theorem common_spoke_card {V : Type} (anchors tips : List V)
    (otherAnchor otherTip : V → Bool)
    (hDisj : ∀ x, otherAnchor x = true → otherTip x = true → False) :
    (orientedPairs anchors tips).countP
      (fun z => (otherAnchor z.1 && otherTip z.2) ||
                (otherTip z.1 && otherAnchor z.2)) =
    anchors.countP otherAnchor * tips.countP otherTip +
    anchors.countP otherTip * tips.countP otherAnchor := by
  have h : ∀ z : V × V,
      (otherAnchor z.1 && otherTip z.2) = true →
      (otherTip z.1 && otherAnchor z.2) = true → False := by
    intro z hz hw
    have hz' := (Bool.and_eq_true _ _ ▸ hz)
    have hw' := (Bool.and_eq_true _ _ ▸ hw)
    exact hDisj z.1 hz'.1 hw'.1
  rw [countP_or_of_disjoint _ _ _ h, countP_orientedPairs, countP_orientedPairs]

/-- The number of common vertices splits into the four role intersections. -/
theorem common_vertex_card {V : Type} (anchors tips : List V)
    (otherAnchor otherTip : V → Bool)
    (hDisj : ∀ x, otherAnchor x = true → otherTip x = true → False) :
    (anchors ++ tips).countP (fun x => otherAnchor x || otherTip x) =
      anchors.countP otherAnchor + anchors.countP otherTip +
      tips.countP otherAnchor + tips.countP otherTip := by
  rw [List.countP_append, countP_or_of_disjoint _ _ _ hDisj,
    countP_or_of_disjoint _ _ _ hDisj]
  omega

/-- The common neighbors in the fixed ordering of the vertex list. -/
def commonNeighbors {V : Type} [DecidableEq V] (verts : List V)
    (adj : V → V → Bool) (a b : V) : List V :=
  verts.filter (fun x => decide (x ≠ a ∧ x ≠ b) && (adj a x && adj b x))

/-- For a duplicate-free list of vertices, reaching codegree `k` is
equivalent to the existence of a duplicate-free book with `k` tips.
Tips are listed in the inherited vertex order, so each tip subset has its
canonical representation. -/
theorem codegree_ge_iff_book {V : Type} [DecidableEq V]
    (verts : List V) (adj : V → V → Bool) (a b : V) (k : Nat) :
    k ≤ (commonNeighbors verts adj a b).length ↔
      ∃ tips : List V, tips.Sublist verts ∧ tips.length = k ∧
        ∀ x ∈ tips, (x ≠ a ∧ x ≠ b) ∧ (adj a x = true ∧ adj b x = true) := by
  let p : V → Bool := fun x => decide (x ≠ a ∧ x ≠ b) && (adj a x && adj b x)
  change k ≤ (verts.filter p).length ↔ _
  constructor
  · intro hk
    refine ⟨(verts.filter p).take k, (List.take_sublist k _).trans List.filter_sublist,
      ?_, ?_⟩
    · simp [List.length_take, Nat.min_eq_left hk]
    · intro x hx
      have hp := (List.mem_filter.mp (List.mem_of_mem_take hx)).2
      simpa [p] using hp
  · rintro ⟨tips, hs, hk, hp⟩
    have hSelf : tips.filter p = tips := List.filter_eq_self.mpr (by
      intro x hx
      simpa [p] using hp x hx)
    have hf := hs.filter p
    rw [hSelf] at hf
    simpa [hk] using hf.length_le

end JSP960.Codegree

namespace JSP960.Codegree

/-- A finite sum over an explicitly enumerated finite space. -/
def sumOn {A : Type} (xs : List A) (f : A → Nat) : Nat :=
  firstSum (xs.map f)

@[simp] private theorem sumOn_nil {A : Type} (f : A → Nat) :
    sumOn [] f = 0 := rfl

@[simp] private theorem sumOn_cons {A : Type} (x : A) (xs : List A) (f : A → Nat) :
    sumOn (x :: xs) f = f x + sumOn xs f := rfl

private theorem sumOn_add {A : Type} (xs : List A) (f g : A → Nat) :
    sumOn xs (fun x => f x + g x) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [sumOn_cons, ih]; omega

private theorem sumOn_zero {A : Type} (xs : List A) :
    sumOn xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem sumOn_comm {A B : Type} (xs : List A) (ys : List B)
    (f : A → B → Nat) :
    sumOn xs (fun x => sumOn ys (f x)) =
      sumOn ys (fun y => sumOn xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [sumOn_zero]
  | cons x xs ih =>
    simp only [sumOn_cons, ih]
    rw [sumOn_add]

private theorem sumOn_mul_right {A : Type} (xs : List A) (f : A → Nat) (q : Nat) :
    sumOn xs f * q = sumOn xs (fun x => f x * q) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.add_mul, ih]

private theorem sumOn_mul_left {A : Type} (xs : List A) (f : A → Nat) (q : Nat) :
    q * sumOn xs f = sumOn xs (fun x => q * f x) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.mul_add, ih]

private theorem squareSum_map {A : Type} (xs : List A) (f : A → Nat) :
    squareSum (xs.map f) = sumOn xs (fun x => f x * f x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, squareSum, sumOn_cons, ih]

/-- Indicator of a Boolean event in natural-number units. -/
def eventIndicator (b : Bool) : Nat := if b then 1 else 0

private theorem eventIndicator_mul (x y : Bool) :
    eventIndicator x * eventIndicator y = eventIndicator (x && y) := by
  cases x <;> cases y <;> rfl

/-- Given samples and formal book certificates, all hit counts. -/
def bookScores {W B : Type} (samples : List W) (books : List B)
    (hit : W → B → Bool) : List Nat :=
  samples.map (fun w => sumOn books (fun b => eventIndicator (hit w b)))

/-- The first score moment is exactly the sum of the single-book queries. -/
theorem bookScores_first {W B : Type} (samples : List W) (books : List B)
    (hit : W → B → Bool) :
    firstSum (bookScores samples books hit) =
      sumOn books (fun b => sumOn samples (fun w => eventIndicator (hit w b))) := by
  exact sumOn_comm samples books _

/-- The second score moment is exactly the sum over ordered pairs of book
certificates. In particular the diagonal and the repeated-anchor cases
cannot be silently dropped. -/
theorem bookScores_second {W B : Type} (samples : List W) (books : List B)
    (hit : W → B → Bool) :
    squareSum (bookScores samples books hit) =
      sumOn books (fun b => sumOn books (fun c =>
        sumOn samples (fun w => eventIndicator (hit w b && hit w c)))) := by
  unfold bookScores
  rw [squareSum_map]
  have h (w : W) :
      sumOn books (fun b => eventIndicator (hit w b)) *
        sumOn books (fun b => eventIndicator (hit w b)) =
      sumOn books (fun b => sumOn books (fun c =>
        eventIndicator (hit w b && hit w c))) := by
    rw [sumOn_mul_right]
    congr
    funext b
    rw [sumOn_mul_left]
    congr
    funext c
    exact eventIndicator_mul _ _
  simp only [h]
  rw [sumOn_comm samples books]
  congr
  funext b
  rw [sumOn_comm samples books]

/-- Conditional finite-population lower certificate with the two
probabilistic inputs left as inequalities. -/
theorem book_threshold_of_query_bounds {W B : Type} (samples : List W) (books : List B)
    (hit : W → B → Bool) {L U : Nat}
    (hSingle : L ≤
      sumOn books (fun b => sumOn samples (fun w => eventIndicator (hit w b))))
    (hTwo :
      sumOn books (fun b => sumOn books (fun c =>
        sumOn samples (fun w => eventIndicator (hit w b && hit w c)))) ≤ U) :
    L * L ≤ positiveCount (bookScores samples books hit) * U := by
  apply second_moment_of_bounds
  · rw [bookScores_first]; exact hSingle
  · rw [bookScores_second]; exact hTwo

end JSP960.Codegree

namespace JSP960.Codegree

/-- Pascal's triangle in the natural numbers. -/
def chooseCount : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseCount n (k + 1) + chooseCount n k

/-- Select `inside` labels satisfying `p` and `outside` other labels.
Every output preserves the order of the universe list. With a duplicate-free
universe this enumerates subsets rather than multisets of positions. -/
def chooseOverlap {V : Type} (p : V → Bool) : List V → Nat → Nat → List (List V)
  | [], 0, 0 => [[]]
  | [], _, _ => []
  | x :: xs, i, j =>
    chooseOverlap p xs i j ++
      if p x then
        match i with
        | 0 => []
        | i' + 1 => (chooseOverlap p xs i' j).map (x :: ·)
      else
        match j with
        | 0 => []
        | j' + 1 => (chooseOverlap p xs i j').map (x :: ·)

/-- Exact hypergeometric numerator: there are `choose k ell` ways to
choose the old tips and `choose (N-k) (k-ell)` ways to choose the new
ones, with the class sizes and requested counts supplied as parameters. -/
theorem chooseOverlap_length {V : Type} (p : V → Bool) (xs : List V) (i j : Nat) :
    (chooseOverlap p xs i j).length =
      chooseCount (xs.countP p) i * chooseCount (xs.countP (fun x => !p x)) j := by
  induction xs generalizing i j with
  | nil => cases i <;> cases j <;> simp [chooseOverlap, chooseCount]
  | cons x xs ih =>
    cases h : p x
    · cases j <;> simp [chooseOverlap, h, ih, List.countP_cons, chooseCount, Nat.mul_add]
    · cases i <;> simp [chooseOverlap, h, ih, List.countP_cons, chooseCount, Nat.add_mul]

theorem mem_chooseOverlap {V : Type} (p : V → Bool) (xs ys : List V) (i j : Nat) :
    ys ∈ chooseOverlap p xs i j ↔
      ys.Sublist xs ∧ ys.countP p = i ∧ ys.countP (fun x => !p x) = j := by
  induction xs generalizing ys i j with
  | nil =>
    cases ys <;> cases i <;> cases j <;> simp [chooseOverlap, List.sublist_nil]
  | cons x xs ih =>
    constructor
    · intro hm
      simp only [chooseOverlap, List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨hs, h₁, h₂⟩ := (ih _ _ _).mp hm
        exact ⟨hs.cons x, h₁, h₂⟩
      · cases h : p x
        · cases j with
          | zero => simp [h] at hm
          | succ j =>
            simp only [h, Bool.false_eq_true, if_false, List.mem_map] at hm
            obtain ⟨tail, ht, rfl⟩ := hm
            obtain ⟨hs, h₁, h₂⟩ := (ih _ _ _).mp ht
            refine ⟨hs.cons₂ x, ?_, ?_⟩
            · simp [List.countP_cons, h, h₁]
            · simp [List.countP_cons, h, h₂]
        · cases i with
          | zero => simp [h] at hm
          | succ i =>
            simp only [h, if_true, List.mem_map] at hm
            obtain ⟨tail, ht, rfl⟩ := hm
            obtain ⟨hs, h₁, h₂⟩ := (ih _ _ _).mp ht
            refine ⟨hs.cons₂ x, ?_, ?_⟩
            · simp [List.countP_cons, h, h₁]
            · simp [List.countP_cons, h, h₂]
    · rintro ⟨hs, h₁, h₂⟩
      simp only [chooseOverlap, List.mem_append]
      rcases List.sublist_cons_iff.mp hs with hskip | ⟨tail, rfl, htail⟩
      · exact Or.inl ((ih _ _ _).mpr ⟨hskip, h₁, h₂⟩)
      · right
        cases h : p x
        · simp only [List.countP_cons, h, Bool.false_eq_true, if_false, Nat.add_zero,
            Bool.not_false, if_true] at h₁ h₂
          cases j with
          | zero => omega
          | succ j =>
            have ht : tail.countP (fun x => !p x) = j := by omega
            simp only [h, Bool.false_eq_true, if_false, List.mem_map]
            exact ⟨tail, (ih _ _ _).mpr ⟨htail, h₁, ht⟩, rfl⟩
        · simp only [List.countP_cons, h, if_true, Bool.not_true, Bool.false_eq_true,
            if_false, Nat.add_zero] at h₁ h₂
          cases i with
          | zero => omega
          | succ i =>
            have ht : tail.countP p = i := by omega
            simp only [h, if_true, List.mem_map]
            exact ⟨tail, (ih _ _ _).mpr ⟨htail, ht, h₂⟩, rfl⟩

end JSP960.Codegree

namespace JSP960.Codegree

private theorem nodup_append_consPrefix {V : Type} (x : V)
    (xs ys : List (List V)) (hx : xs.Nodup) (hy : ys.Nodup)
    (ha : ∀ z ∈ xs, x ∉ z) :
    (xs ++ ys.map (x :: ·)).Nodup := by
  change List.Pairwise (fun a b => a ≠ b) _ at hx hy ⊢
  rw [List.pairwise_append, List.pairwise_map]
  refine ⟨hx, hy.imp ?_, ?_⟩
  · intro a b hab heq
    exact hab (List.cons.inj heq).2
  · intro a hma b hmb hab
    obtain ⟨tail, _, rfl⟩ := List.mem_map.mp hmb
    exact ha a hma (hab.symm ▸ List.mem_cons_self)

theorem chooseOverlap_nodup {V : Type} (p : V → Bool) (xs : List V) (i j : Nat)
    (hn : xs.Nodup) : (chooseOverlap p xs i j).Nodup := by
  induction xs generalizing i j with
  | nil => cases i <;> cases j <;> simp [chooseOverlap]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    have ha : ∀ z ∈ chooseOverlap p xs i j, x ∉ z := by
      intro z hz hmx
      exact hx (((mem_chooseOverlap p xs z i j).mp hz).1.subset hmx)
    cases h : p x
    · cases j with
      | zero => simpa [chooseOverlap, h] using ih i 0 hxs
      | succ j => simpa [chooseOverlap, h] using
          nodup_append_consPrefix x _ _ (ih i (j+1) hxs) (ih i j hxs) ha
    · cases i with
      | zero => simpa [chooseOverlap, h] using ih 0 j hxs
      | succ i => simpa [chooseOverlap, h] using
          nodup_append_consPrefix x _ _ (ih (i+1) j hxs) (ih i j hxs) ha

private theorem countP_partition {V : Type} (p : V → Bool) (xs : List V) :
    xs.countP p + xs.countP (fun x => !p x) = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp only [List.countP_cons, h, Bool.false_eq_true, Bool.not_false,
      Bool.not_true, if_false, if_true, List.length_cons] <;> omega

private theorem filter_mem_eq_of_sublist {V : Type} [DecidableEq V] (old univ : List V)
    (h : old.Sublist univ) (hn : univ.Nodup) :
    univ.filter (fun x => decide (x ∈ old)) = old := by
  induction univ generalizing old with
  | nil => simp at h; simp [h]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    rcases List.sublist_cons_iff.mp h with hs | ⟨tail, rfl, ht⟩
    · have hnold : x ∉ old := fun hm => hx (hs.subset hm)
      simpa [List.filter_cons, hnold] using ih old hs hxs
    · have hFilt :
          xs.filter (fun y => decide (y ∈ x :: tail)) =
            xs.filter (fun y => decide (y ∈ tail)) :=
        List.filter_congr (by
          intro y hy
          have hne : y ≠ x := fun e => hx (e ▸ hy)
          simp [List.mem_cons, hne])
      rw [List.filter_cons, if_pos (decide_eq_true (List.mem_cons_self)), hFilt, ih tail ht hxs]

/-- The same-anchor numerator with the old tip set specified by a canonical
sublist. The selected lists are duplicate-free as a family, and their exact
membership is certified by `mem_chooseOverlap`. -/
theorem same_anchor_overlap_table {V : Type} [DecidableEq V]
    (old univ : List V) (hOld : old.Sublist univ) (hNoDup : univ.Nodup) (ell : Nat) :
    (chooseOverlap (fun x => decide (x ∈ old)) univ ell (old.length - ell)).length =
      chooseCount old.length ell *
        chooseCount (univ.length - old.length) (old.length - ell) := by
  have h := filter_mem_eq_of_sublist old univ hOld hNoDup
  let p : V → Bool := fun x => decide (x ∈ old)
  change (chooseOverlap p univ ell (old.length - ell)).length = _
  have hIn : univ.countP p = old.length := by
    rw [List.countP_eq_length_filter]
    rw [show univ.filter p = old from h]
  have hOut : univ.countP (fun x => !p x) = univ.length - old.length := by
    have sh := countP_partition p univ
    rw [hIn] at sh
    omega
  rw [chooseOverlap_length, hIn, hOut]

end JSP960.Codegree


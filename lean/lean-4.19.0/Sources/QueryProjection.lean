module

public import Std
@[expose] public section

/-!
# Finite query projection

An empirical sample list is a finite law with equal mass on its entries;
repeated entries keep their multiplicity. Two lists of the same nonzero size
`N` have event total variation at most `k/N` exactly when `CountTVBound` holds.
The lemmas below do not assume that edges are independent or exchangeable.
-/

namespace JSP960.QueryProjection

universe u v w

/-- Count occurrences of an event, keeping the sample's multiplicities. -/
def eventCount {α : Type u} (event : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if event x then 1 else 0) + eventCount event xs

@[simp] theorem eventCount_map {α : Type u} {β : Type v}
    (xs : List α) (f : α → β) (event : β → Bool) :
    eventCount event (xs.map f) = eventCount (fun x => event (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, eventCount, ih]

/-- Finite event-TV in units of one atom, for samples of a common size.
The inequalities also make sense without the common-size interpretation. -/
def CountTVBound {α : Type u} (xs ys : List α) (k : Nat) : Prop :=
  ∀ event : α → Bool,
    eventCount event xs ≤ eventCount event ys + k ∧
    eventCount event ys ≤ eventCount event xs + k

/-- Pull back any observable event through the query. -/
theorem countTV_map {α : Type u} {β : Type v} {xs ys : List α} {k : Nat}
    (h : CountTVBound xs ys k) (f : α → β) :
    CountTVBound (xs.map f) (ys.map f) k := by
  intro event
  simpa only [eventCount_map] using h (fun x => event (f x))

/-- Two successive approximations pay the sum of their event-TV errors. -/
theorem countTV_triangle {α : Type u} {xs ys zs : List α} {k l : Nat}
    (hxy : CountTVBound xs ys k) (hyz : CountTVBound ys zs l) :
    CountTVBound xs zs (k + l) := by
  intro event
  obtain ⟨h₁, h₂⟩ := hxy event
  obtain ⟨h₃, h₄⟩ := hyz event
  constructor <;> omega

private theorem eventCount_le_add_bad {α : Type u}
    (xs : List α) (left right bad : α → Bool)
    (h : ∀ x, left x = true → right x = false → bad x = true) :
    eventCount left xs ≤ eventCount right xs + eventCount bad xs := by
  induction xs with
  | nil => simp [eventCount]
  | cons x xs ih =>
    cases hl : left x <;> cases hr : right x
    · simp [eventCount, hl, hr]
      omega
    · simp [eventCount, hl, hr]
      omega
    · simp [eventCount, hl, hr, h x hl hr]
      omega
    · simp [eventCount, hl, hr]
      omega

/-- A shared finite sample is a coupling: disagreement only on `bad` pays at
most its mass after any event query. -/
theorem countTV_of_coupling {Ω : Type u} {α : Type v}
    (xs : List Ω) (f g : Ω → α) (bad : Ω → Bool)
    (h : ∀ x, bad x = false → f x = g x) :
    CountTVBound (xs.map f) (xs.map g) (eventCount bad xs) := by
  intro event
  simp only [eventCount_map]
  have key : ∀ x, event (f x) ≠ event (g x) → bad x = true := by
    intro x neq
    cases hb : bad x
    · exact False.elim (neq (congrArg event (h x hb)))
    · rfl
  constructor
  · apply eventCount_le_add_bad
    intro x h₁ h₂
    exact key x (by rw [h₁, h₂]; decide)
  · apply eventCount_le_add_bad
    intro x h₁ h₂
    exact key x (by rw [h₁, h₂]; decide)

/-- Given an encoding of all available edges by `E`, a deterministic mask
assigns a source edge to each visible index `V`. It may erase or relabel bits. -/
def readMask {E : Type u} {V : Type v} (embedding : V → E)
    (bits : E → Bool) : V → Bool :=
  fun v => bits (embedding v)

theorem readMask_comp {E : Type u} {V : Type v} {W : Type w}
    (embedding : V → E) (submask : W → V) (bits : E → Bool) :
    readMask submask (readMask embedding bits) = readMask (embedding ∘ submask) bits :=
  rfl

/-- A full induced-block comparison therefore gives a comparison on every
prescribed labeled submask, with unchanged count-TV error. -/
theorem countTV_mask {E : Type u} {V : Type v}
    {xs ys : List (E → Bool)} {k : Nat}
    (h : CountTVBound xs ys k) (embedding : V → E) :
    CountTVBound (xs.map (readMask embedding)) (ys.map (readMask embedding)) k :=
  countTV_map h (readMask embedding)

/-- Cross-multiplied event-TV for sample lists of potentially different sizes.
If both sizes and `den` are positive, the error bound is `num / den`.
The form below avoids rational roundoff and does not require equal weight grids. -/
def FractionalTVBound {α : Type u} (xs ys : List α) (num den : Nat) : Prop :=
  ∀ ev : α → Bool,
    (den * (ys.length * eventCount ev xs)
      ≤ den * (xs.length * eventCount ev ys) + num * (xs.length * ys.length)) ∧
    (den * (xs.length * eventCount ev ys)
      ≤ den * (ys.length * eventCount ev xs) + num * (xs.length * ys.length))

/-- Projection preserves the same normalized error even if the two laws
come from different finite rational weight grids. -/
theorem fractionalTV_map {α : Type u} {β : Type v} {xs ys : List α}
    {num den : Nat} (h : FractionalTVBound xs ys num den) (f : α → β) :
    FractionalTVBound (xs.map f) (ys.map f) num den := by
  intro ev
  simpa only [List.length_map, eventCount_map] using h (fun x => ev (f x))

theorem eventCount_le_length {α : Type u} (ev : α → Bool) (xs : List α) :
    eventCount ev xs ≤ xs.length := by
  induction xs with
  | nil => simp [eventCount]
  | cons x xs ih =>
    cases hx : ev x <;> simp [eventCount, hx] <;> omega

private theorem eventCount_true {α : Type u} (xs : List α) :
    eventCount (fun _ => true) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [eventCount, ih, Nat.add_comm]

theorem eventCount_filter_split {α : Type u} (ev keep : α → Bool) (xs : List α) :
    eventCount ev xs =
      eventCount ev (xs.filter keep) + eventCount ev (xs.filter (fun x => !(keep x))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hk : keep x <;> cases he : ev x <;>
      simp [List.filter, eventCount, hk, he, ih] <;> omega

/-- Conditioning a finite law on a nonempty retained event changes its
distribution by at most the mass discarded. The bound is also valid after
reading any deterministic mask, by `fractionalTV_map`. -/
theorem fractionalTV_filter {α : Type u} (xs : List α) (keep : α → Bool) :
    FractionalTVBound xs (xs.filter keep)
      (xs.filter (fun x => !(keep x))).length xs.length := by
  let ys := xs.filter keep
  let zs := xs.filter (fun x => !(keep x))
  change FractionalTVBound xs ys zs.length xs.length
  intro ev
  have hn : xs.length = ys.length + zs.length := by
    simpa only [eventCount_true, ys, zs] using eventCount_filter_split (fun _ => true) keep xs
  have he : eventCount ev xs = eventCount ev ys + eventCount ev zs :=
    eventCount_filter_split ev keep xs
  have h₁ : ys.length * eventCount ev zs ≤ zs.length * ys.length := by
    rw [Nat.mul_comm zs.length ys.length]
    exact Nat.mul_le_mul_left _ (eventCount_le_length ev zs)
  have h₂ : zs.length * eventCount ev ys ≤ zs.length * ys.length :=
    Nat.mul_le_mul_left _ (eventCount_le_length ev ys)
  have hf : ys.length * eventCount ev xs ≤
      xs.length * eventCount ev ys + zs.length * ys.length := by
    rw [hn, he]
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  have hb : xs.length * eventCount ev ys ≤
      ys.length * eventCount ev xs + zs.length * ys.length := by
    rw [hn, he]
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  have hM : xs.length * (zs.length * ys.length) = zs.length * (xs.length * ys.length) :=
    Nat.mul_left_comm _ _ _
  constructor
  · have h' := Nat.mul_le_mul_left xs.length hf
    rwa [Nat.mul_add, hM] at h'
  · have h' := Nat.mul_le_mul_left xs.length hb
    rwa [Nat.mul_add, hM] at h'

/-- For a visible triangle condition `outer` and a stronger full condition
`inner`, the possible extra effect on observed bits is bounded by the mass
rejected by `inner`, under the `outer`-conditioned law. No independence or
smallness of that conditional rejection probability is asserted. -/
theorem fractionalTV_nested_mask {α : Type u} {β : Type v}
    (xs : List α) (outer inner : α → Bool) (read : α → β) :
    FractionalTVBound ((xs.filter outer).map read)
      (((xs.filter outer).filter inner).map read)
      (((xs.filter outer).filter (fun x => !(inner x))).length)
      (xs.filter outer).length :=
  fractionalTV_map (fractionalTV_filter (xs.filter outer) inner) read

/-- Add the weights of sample entries with multiplicity. -/
def sumWeight {α : Type u} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumWeight f xs

private theorem eventCount_append {α : Type u} (ev : α → Bool) (xs ys : List α) :
    eventCount ev (xs ++ ys) = eventCount ev xs + eventCount ev ys := by
  induction xs with
  | nil => simp [eventCount]
  | cons x xs ih => simp [eventCount, ih, Nat.add_assoc]

private theorem eventCount_constMap {α : Type u} {β : Type v}
    (ev : α → Bool) (x : α) (ys : List β) :
    eventCount ev (ys.map (fun _ => x)) = if ev x then ys.length else 0 := by
  induction ys with
  | nil => simp [eventCount]
  | cons y ys ih =>
    cases he : ev x <;> simp [eventCount, he, ih, Nat.add_comm]

private theorem filter_length {α : Type u} (ev : α → Bool) (xs : List α) :
    (xs.filter ev).length = eventCount ev xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases he : ev x <;> simp [List.filter, eventCount, he, ih, Nat.add_comm]

private theorem eventCount_false {α : Type u} (xs : List α) :
    eventCount (fun _ => false) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [eventCount, ih]

/-- Enumerate two independent finite uniform entries, keeping repetitions. -/
def pairs {α : Type u} {β : Type v} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x, y)))

theorem eventCount_pairs {α : Type u} {β : Type v}
    (xs : List α) (ys : List β) (p : α → Bool) (q : β → Bool) :
    eventCount (fun z : α × β => p z.1 && q z.2) (pairs xs ys)
      = eventCount p xs * eventCount q ys := by
  induction xs with
  | nil => simp [pairs, eventCount]
  | cons x xs ih =>
    simp only [pairs, List.flatMap_cons, eventCount_append, eventCount_map] at *
    rw [ih, eventCount]
    cases hp : p x <;> simp [hp, Nat.add_mul, eventCount_false]

/-- Uniform product samples, filtered to the allowed (visible, hidden)
entries and pushed to their visible coordinates. -/
def visibleCompletions {α : Type u} {β : Type v}
    (xs : List α) (ys : List β) (ok : α → β → Bool) : List α :=
  ((pairs xs ys).filter (fun z => ok z.1 z.2)).map Prod.fst

/-- The visible conditional likelihood is exactly its completion count.
The normalizer is obtained by setting `ev` identically true. -/
theorem eventCount_visibleCompletions {α : Type u} {β : Type v}
    (xs : List α) (ys : List β) (ok : α → β → Bool) (ev : α → Bool) :
    eventCount ev (visibleCompletions xs ys ok) =
      sumWeight (fun x => if ev x then eventCount (ok x) ys else 0) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [visibleCompletions, pairs, List.flatMap_cons,
      List.filter_append, List.map_append, eventCount_append] at *
    rw [ih]
    simp only [List.filter_map, List.map_map, Function.comp_def,
      eventCount_constMap, filter_length, sumWeight]

/-- Two independent hidden completions given the **same** visible entry give
the product of their completion counts; with identical hidden pools this is
the square. This is the exact counting part of the two-replica argument,
not an estimate on its second moment. -/
theorem eventCount_visibleCompletions_twoReplica {α : Type u} {β : Type v} {γ : Type w}
    (xs : List α) (ys : List β) (zs : List γ)
    (ok₁ : α → β → Bool) (ok₂ : α → γ → Bool) (ev : α → Bool) :
    eventCount ev (visibleCompletions xs (pairs ys zs)
      (fun x yz => ok₁ x yz.1 && ok₂ x yz.2)) =
    sumWeight (fun x => if ev x then eventCount (ok₁ x) ys * eventCount (ok₂ x) zs else 0) xs := by
  rw [eventCount_visibleCompletions]
  simp only [eventCount_pairs]

end JSP960.QueryProjection

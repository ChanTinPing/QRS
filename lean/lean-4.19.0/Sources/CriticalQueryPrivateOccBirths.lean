module

public import CriticalQueryPrivateOccField
@[expose] public section

/-!
# Chronological labels versus private occurrence coordinates
The true exploration discovers each physical vertex at most once. Its
chronological birth log embeds into the unpruned occurrence forest. A
prospective private coordinate belongs to a parent occurrence, not to the
unordered physical host edge, so the reference may branch repeatedly on
the same host label elsewhere without read reuse.
-/
namespace JSP960.CriticalQuery.Reference.Occurrence
open Finset
variable {V E : Type*}

abbrev Addr (V : Type*) := ℕ × List V

def child (a : Addr V) (z : V) : Addr V := (a.1,z::a.2)

theorem child_injective_pair : Function.Injective
    (fun a : Addr V × V => child a.1 a.2) := by
  rintro ⟨⟨i,A⟩,x⟩ ⟨⟨j,B⟩,y⟩ h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  obtain ⟨h3,h4⟩ := List.cons.inj h2
  change i=j at h1
  change x=y at h3
  change A=B at h4
  subst j
  subst y
  subst B
  rfl

structure Births (V : Type*) where
  label : ℕ → V
  parent : ℕ → Option ℕ
  earlier : ∀ (i j : ℕ), parent i = some j → j < i

def address (F : Births V) (i : ℕ) : Addr V :=
  match _h : F.parent i with
  | none => (i,[F.label i])
  | some j => child (address F j) (F.label i)
termination_by i
decreasing_by exact F.earlier _ _ _h

theorem address_root (F : Births V) (i : ℕ) (h : F.parent i = none) :
    address F i = (i,[F.label i]) := by
  rw [address,h]

theorem address_child (F : Births V) (i j : ℕ) (h : F.parent i = some j) :
    address F i = child (address F j) (F.label i) := by
  rw [address,h]

theorem address_head (F : Births V) (i : ℕ) :
    (address F i).2.head? = some (F.label i) := by
  cases hp : F.parent i with
  | none => simp [address_root F i hp]
  | some j => simp [address_child F i j hp,child]

/-- Distinct genuine parent occurrences and distinct candidate sites give
fresh private coordinates. Restrict label uniqueness to actual processed
indices so a finite birth log may be harmlessly padded outside its range. -/
theorem fresh_query_iff (F : Births V) (m i j : ℕ) (x y : V)
    (hi : i<m) (hj : j<m)
    (hlabel : ∀ a<m, ∀ b<m, F.label a=F.label b → a=b) :
    child (address F i) x = child (address F j) y ↔ i=j ∧ x=y := by
  constructor
  · intro h
    have hh := child_injective_pair (a₁ := (address F i,x)) (a₂ := (address F j,y)) h
    have ha : address F i = address F j := congrArg Prod.fst hh
    have hL := congrArg (fun a : Addr V => a.2.head?) ha
    change (address F i).2.head? = (address F j).2.head? at hL
    rw [address_head,address_head] at hL
    exact ⟨hlabel i hi j hj (Option.some.inj hL),congrArg Prod.snd hh⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Path to the root, excluding the root itself. Its addresses are exactly
the positive Bernoulli clocks required by one private descendant. -/
def ancestry [DecidableEq V] (root : ℕ) : List V → Finset (Addr V)
  | [] => ∅
  | [_] => ∅
  | a::b::xs => insert (root,a::b::xs) (ancestry root (b::xs))

theorem ancestry_child [DecidableEq V] (a : Addr V) (z : V) (ha : a.2 ≠ []) :
    ancestry (child a z).1 (child a z).2 =
      insert (child a z) (ancestry a.1 a.2) := by
  obtain ⟨r,p⟩ := a
  cases p with
  | nil => exact (ha rfl).elim
  | cons y ys => rfl

theorem address_nonempty (F : Births V) (i : ℕ) : (address F i).2 ≠ [] := by
  intro he
  have hh := address_head F i
  rw [he] at hh
  cases hh

def live [DecidableEq V] (ω : Addr V→Bool) (a : Addr V) : Prop :=
  ∀ x ∈ ancestry a.1 a.2, ω x=true

theorem live_child [DecidableEq V] (ω : Addr V→Bool) (a : Addr V) (z : V)
    (ha : a.2≠[]) :
    live ω (child a z) ↔ ω (child a z)=true ∧ live ω a := by
  unfold live
  rw [ancestry_child a z ha]
  simp

/-- All genuine births lie in the private forest if each accepted child
has positive proposal clock.  Independent root labels are not required
for this pathwise result; root-density comparison is a separate step. -/
theorem true_births_live [DecidableEq V] (F : Births V) (ω : Addr V→Bool) (m : ℕ)
    (hborn : ∀ i<m, ∀ j, F.parent i=some j → ω (child (address F j) (F.label i))=true)
    (i : ℕ) (hi : i<m) : live ω (address F i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases hp : F.parent i with
    | none =>
      rw [address_root F i hp]
      simp [live,ancestry]
    | some j =>
      rw [address_child F i j hp,live_child ω _ _ (address_nonempty F j)]
      have hji : j < i := F.earlier i j hp
      exact ⟨hborn i hi j hp,ih j hji (hji.trans hi)⟩

variable [Fintype E] [DecidableEq E]

/-- Overlapping paths pay exactly once per addressed clock; adaptive
selection of a *random* witness will use a sum over these fixed supports.
No product over paths with shared ancestry is taken. -/
theorem marked_forest_witness_mass (f : Addr V→E) (A : Finset (Addr V)) (q : ℝ)
    (hq0 : 0≤q) (hq1 : q≤1) :
    (∑ ω : E→Bool, if ∀ a∈A, ω (f a)=true
      then (bitField q hq0 hq1).mass ω else 0) = q^(A.image f).card := by
  have he (ω : E→Bool) :
      (∀ a∈A, ω (f a)=true) ↔ ∀ z∈A.image f, ω z=true := by
    constructor
    · intro h z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      exact h a ha
    · exact fun h a ha => h _ (mem_image_of_mem _ ha)
  simp_rw [he]
  exact positive_witness_mass (A.image f) q hq0 hq1

#print axioms fresh_query_iff
#print axioms true_births_live
#print axioms marked_forest_witness_mass
end JSP960.CriticalQuery.Reference.Occurrence

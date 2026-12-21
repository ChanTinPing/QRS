module

public import Lean
@[expose] public section

/-!
# Deterministic invariants of the terminal triangle-removal graph

An edge record stores its two endpoints. Incidence and adjacency ignore their
order. In an application to simple graphs, the list stores each undirected edge
once. The arithmetic step lemmas hold more generally for lists, and therefore
do not require a separately assumed simplicity invariant.

No distributional properties of the random continuation, including the C4
statistic or its TV separation, are asserted in this file.
-/

namespace JSP960.TerminalInvariants

abbrev Edge := Nat × Nat
abbrev Graph := List Edge

def incident (v : Nat) (e : Edge) : Bool :=
  decide (v = e.1) || decide (v = e.2)

def degree (g : Graph) (v : Nat) : Nat :=
  g.countP (incident v)

def adjacent (g : Graph) (a b : Nat) : Prop :=
  (a, b) ∈ g ∨ (b, a) ∈ g

def triangle (g : Graph) (a b c : Nat) : Prop :=
  a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
    adjacent g a b ∧ adjacent g b c ∧ adjacent g c a

def triangleFree (g : Graph) : Prop :=
  ∀ a b c, ¬ triangle g a b c

/-- A stopped scan has no triangle that remains eligible. -/
def IsTerminal (g : Graph) : Prop :=
  ¬ ∃ a b c, triangle g a b c

theorem terminal_triangleFree {g : Graph} (h : IsTerminal g) :
    triangleFree g := by
  intro a b c habc
  exact h ⟨a, b, c, habc⟩

/-- The stored ordering of an edge may be either orientation. -/
def Represents (e : Edge) (a b : Nat) : Prop :=
  e = (a, b) ∨ e = (b, a)

theorem incident_of_represents {e : Edge} {a b : Nat}
    (h : Represents e a b) (v : Nat) :
    incident v e = incident v (a, b) := by
  rcases h with h | h <;> subst e
  · rfl
  · unfold incident
    exact Bool.or_comm _ _

/-- One deletion removes precisely the three listed edges; all other edges
    stay, and the list ordering is immaterial. -/
inductive Step : Graph → Graph → Prop where
  | remove (g g' : Graph) (a b c : Nat) (ab bc ca : Edge)
      (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
      (eab : Represents ab a b) (ebc : Represents bc b c) (eca : Represents ca c a)
      (hperm : g.Perm (ab :: bc :: ca :: g')) : Step g g'

private theorem countP_perm {α : Type} (p : α → Bool)
    {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    l₁.countP p = l₂.countP p := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [List.countP_cons, ih]
  | swap _ _ _ => simp only [List.countP_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem step_edgeCount {g g' : Graph} (h : Step g g') :
    g.length = g'.length + 3 := by
  cases h with
  | remove _ _ _ _ _ _ _ _ _ _ _ _ hperm =>
    have hh := hperm.length_eq
    simp only [List.length_cons] at hh
    omega

/-- The exact degree loss is two at a vertex of the deleted triangle and zero
    elsewhere. In particular each one-step loss is even. -/
theorem step_degree {g g' : Graph} (h : Step g g') (v : Nat) :
    ∃ j : Nat, j ≤ 1 ∧ degree g v = degree g' v + 2 * j := by
  cases h with
  | remove a b c ab bc ca hab hbc hca eab ebc eca hperm =>
    have hh := countP_perm (incident v) hperm
    simp only [List.countP_cons, incident_of_represents eab,
      incident_of_represents ebc, incident_of_represents eca] at hh
    change degree g v = _ at hh
    by_cases va : v = a
    · subst v
      refine ⟨1, by decide, ?_⟩
      have hac : a ≠ c := Ne.symm hca
      simp [incident, hab, hac, degree] at hh
      unfold degree
      omega
    · by_cases vb : v = b
      · subst v
        refine ⟨1, by decide, ?_⟩
        simp [incident, va, hbc, degree] at hh
        unfold degree
        omega
      · by_cases vc : v = c
        · subst v
          have hcb : c ≠ b := Ne.symm hbc
          refine ⟨1, by decide, ?_⟩
          simp [incident, hca, hcb, degree] at hh
          unfold degree
          omega
        · refine ⟨0, by decide, ?_⟩
          simpa [incident, va, vb, vc, degree] using hh

/-- Eligibility is equivalent to the existence of a legal removal step. -/
theorem terminal_iff_no_step (g : Graph) :
    IsTerminal g ↔ ¬ ∃ g' : Graph, Step g g' := by
  constructor
  · rintro ht ⟨g', hs⟩
    cases hs with
    | remove a b c ab bc ca hab hbc hca eab ebc eca hp =>
      have memAB : ab ∈ g := (hp.mem_iff).mpr (by simp)
      have memBC : bc ∈ g := (hp.mem_iff).mpr (by simp)
      have memCA : ca ∈ g := (hp.mem_iff).mpr (by simp)
      apply ht
      refine ⟨a, b, c, hab, hbc, hca, ?_, ?_, ?_⟩
      · rcases eab with he | he <;> subst ab
        · exact Or.inl memAB
        · exact Or.inr memAB
      · rcases ebc with he | he <;> subst bc
        · exact Or.inl memBC
        · exact Or.inr memBC
      · rcases eca with he | he <;> subst ca
        · exact Or.inl memCA
        · exact Or.inr memCA
  · rintro hn ⟨a, b, c, hab, hbc, hca, hadjAB, hadjBC, hadjCA⟩
    have choose {x y : Nat} (h : adjacent g x y) :
        ∃ e : Edge, Represents e x y ∧ e ∈ g := by
      rcases h with he | he
      · exact ⟨(x, y), Or.inl rfl, he⟩
      · exact ⟨(y, x), Or.inr rfl, he⟩
    obtain ⟨ab, eab, memAB⟩ := choose hadjAB
    obtain ⟨bc, ebc, memBC⟩ := choose hadjBC
    obtain ⟨ca, eca, memCA⟩ := choose hadjCA
    have distinct {x y z : Nat} {e f : Edge} (h : x ≠ z)
        (he : Represents e x y) (hf : Represents f y z) : e ≠ f := by
      rcases he with he | he <;> rcases hf with hf | hf <;> subst e <;> subst f
      all_goals intro hh; have hh' := Prod.mk.inj hh; omega
    have nb := (distinct (Ne.symm hca) eab ebc).symm
    have nc := distinct (Ne.symm hbc) eca eab
    have nd := (distinct (Ne.symm hab) ebc eca).symm
    letI : BEq Edge := instBEqOfDecidableEq
    have mb : bc ∈ g.erase ab := (List.mem_erase_of_ne nb).mpr memBC
    have mc₁ : ca ∈ g.erase ab := (List.mem_erase_of_ne nc).mpr memCA
    have mc : ca ∈ (g.erase ab).erase bc := (List.mem_erase_of_ne nd).mpr mc₁
    have hperm := (List.perm_cons_erase memAB).trans
      (((List.perm_cons_erase mb).trans ((List.perm_cons_erase mc).cons bc)).cons ab)
    exact hn ⟨_, Step.remove _ _ a b c ab bc ca hab hbc hca eab ebc eca hperm⟩

/-- Any finite sequence of accepted deletions. -/
inductive Runs : Graph → Graph → Prop where
  | refl (g : Graph) : Runs g g
  | tail {g h k : Graph} : Runs g h → Step h k → Runs g k

theorem run_edgeCount_mod_three {g g' : Graph} (h : Runs g g') :
    g'.length % 3 = g.length % 3 := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    have hl := step_edgeCount hs
    omega

theorem run_degree_mod_two {g g' : Graph} (h : Runs g g') (v : Nat) :
    degree g' v % 2 = degree g v % 2 := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨j, _, hj⟩ := step_degree hs v
    omega

/-- For a run started at the complete graph, its standard initial degree and
    edge count identify the numerical congruences. Only vertices below n are
    in the complete-graph vertex set. -/
theorem three_constraints
    {g g' : Graph} {n : Nat}
    (h : Runs g g') (ht : IsTerminal g')
    (hd : ∀ v < n, degree g v = n - 1)
    (he : g.length = n * (n - 1) / 2) :
    triangleFree g' ∧
    (∀ v < n, degree g' v % 2 = (n - 1) % 2) ∧
    g'.length % 3 = (n * (n - 1) / 2) % 3 := by
  refine ⟨terminal_triangleFree ht, ?_, ?_⟩
  · intro v hv
    rw [run_degree_mod_two h v, hd v hv]
  · rw [run_edgeCount_mod_three h, he]

end JSP960.TerminalInvariants

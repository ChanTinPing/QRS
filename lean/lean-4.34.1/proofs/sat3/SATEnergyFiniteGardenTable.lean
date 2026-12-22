module

public import SATEnergyGardenMarkPrior
public import SATEnergyMacroWordFactory
public import SATEnergyOrdinarySignedProfile
@[expose] public section

/-! Deterministic bridge from genuinely balanced typed socket inventories
to the existing finite macro sampler. The color-preserving equivalence only
indexes the right sockets; Garden still makes the actual random matching.
No window estimate or entropy claim is included. -/

noncomputable section
open scoped Classical BigOperators
open Finset Set Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.CensusReturn

open EnergyBridge

section ColorMatch

variable {L R A : Type} [Finite L] [Finite R]

/-- Literal equality of every color-fiber size gives an indexing equivalence
with no substitution of labels. -/
def balancedSocketEquiv (l : L → A) (r : R → A)
    (h : ∀ a, Nat.card {k // l k = a} = Nat.card {j // r j = a}) : L ≃ R :=
  Equiv.ofFiberEquiv (f := l) (g := r) (fun a => by
    letI : Fintype {k // l k = a} := Fintype.ofFinite _
    letI : Fintype {j // r j = a} := Fintype.ofFinite _
    exact Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h a))

theorem balancedSocketEquiv_color (l : L → A) (r : R → A)
    (h : ∀ a, Nat.card {k // l k = a} = Nat.card {j // r j = a}) (k : L) :
    r (balancedSocketEquiv l r h k) = l k :=
  Equiv.ofFiberEquiv_map (f := l) (g := r) _ k

end ColorMatch

section DeterministicMacro

variable {A : Type} [Fintype A] {b : ℕ} [NeZero b]

abbrev LiveMacroColour (l : Fin b → A) := Set.range l

def liveMacroColour (l : Fin b → A) (x : Fin b) : LiveMacroColour l :=
  ⟨l x,⟨x,rfl⟩⟩

def macroColourPrior (l : Fin b → A) : Probe.Law (LiveMacroColour l) :=
  push (Probe.uniform (Fin b)) (liveMacroColour l)

omit [Fintype A] in
theorem macroColourPrior_weight (l : Fin b → A) (a : LiveMacroColour l) :
    (macroColourPrior l).w a = (pile (liveMacroColour l) a : ℝ) / b := by
  let f : LiveMacroColour l → ℝ := fun y => if y = a then 1 else 0
  have h (q : Probe.Law (LiveMacroColour l)) : q.w a = avg q f := by
    simp [avg,f,mul_ite]
  rw [h,macroColourPrior,avg_push,uniform_indicator_mass,Fintype.card_fin,pile,Fintype.card_subtype]

omit [Fintype A] in
theorem macroColourPrior_pos (l : Fin b → A) (a : LiveMacroColour l) :
    0 < (macroColourPrior l).w a := by
  obtain ⟨x,hx⟩ := a.property
  have hxa : liveMacroColour l x = a := Subtype.ext hx
  let f : LiveMacroColour l → ℝ := fun y => if y = a then 1 else 0
  have h (q : Probe.Law (LiveMacroColour l)) : q.w a = avg q f := by
    simp [avg,f,mul_ite]
  rw [h, macroColourPrior, avg_push]
  change 0 < ∑ y : Fin b, (Probe.uniform (Fin b)).w y * f (liveMacroColour l y)
  have h₀ (y : Fin b) : 0 ≤ f (liveMacroColour l y) := by
    unfold f
    split <;> norm_num
  have h₁ : f (liveMacroColour l x) = 1 := by simp [f,hxa]
  have hp : 0 < (Probe.uniform (Fin b)).w x := by
    change 0 < ((Fintype.card (Fin b) : ℝ))⁻¹
    rw [Fintype.card_fin]
    exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos b))
  have hs := Finset.single_le_sum
    (f := fun y : Fin b => (Probe.uniform (Fin b)).w y * f (liveMacroColour l y))
    (fun y _ => mul_nonneg ((Probe.uniform (Fin b)).nonneg y) (h₀ y)) (Finset.mem_univ x)
  exact (mul_pos hp (h₁.symm ▸ zero_lt_one)).trans_le hs

/-- Turn a finite balanced macro table into `Garden`. Its left and right
colors are aligned by the indexing equivalence, but are still matched
randomly in the physical finite factory. Unused colors are omitted only
from the finite sampler alphabet. -/
def fixedBalancedGarden (l : Fin b → A) : Garden (LiveMacroColour l) PUnit PUnit b where
  p := macroColourPrior l
  hp := macroColourPrior_pos l
  q := atom PUnit.unit
  tag _ := PUnit.unit
  left _ := liveMacroColour l
  right _ := liveMacroColour l
  ml a := by
    rw [avg_atom,macroColourPrior_weight]
    exact (mul_div_cancel₀ _ (show (b : ℝ) ≠ 0 by exact_mod_cast NeZero.ne b)).symm
  mr a := by
    rw [avg_atom,macroColourPrior_weight]
    exact (mul_div_cancel₀ _ (show (b : ℝ) ≠ 0 by exact_mod_cast NeZero.ne b)).symm

end DeterministicMacro

section TrueInventory

variable {A V : Type} [Fintype A] [Fintype V]
variable {u : ℕ} (degree : V → ℕ)

abbrev OrderedVariablePorts := Σ v : V, Fin (degree v)

/-- Assign each literal exactly the owner and physical sign of the
corresponding genuine right-hand socket, in the layout used by Garden. -/
def inventoryOfBalancedWords (l : Ports u → A) (r : OrderedVariablePorts degree → A)
    (sign : A → Bool)
    (h : ∀ a, Nat.card {k // l k = a} = Nat.card {j // r j = a}) :
    Inventory (Fintype.card V) u :=
  fun i => ((Fintype.equivFin V) ((balancedSocketEquiv l r h i).1),
    sign (r (balancedSocketEquiv l r h i)))

omit [Fintype A] in
theorem inventoryOfBalancedWords_signedOwnerProfile
    (l : Ports u → A) (r : OrderedVariablePorts degree → A) (sign : A → Bool)
    (h : ∀ a, Nat.card {k // l k = a} = Nat.card {j // r j = a})
    (v : V) (s : Bool) :
    signedOwnerProfile (inventoryOfBalancedWords degree l r sign h) (Fintype.equivFin V v) s =
      Nat.card {q : OrderedVariablePorts degree // q.1 = v ∧ sign (r q) = s} := by
  unfold signedOwnerProfile
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (balancedSocketEquiv l r h)
  intro i
  simp only [inventoryOfBalancedWords, Prod.ext_iff, Equiv.apply_eq_iff_eq]

omit [Fintype A] in
theorem inventoryOfBalancedWords_sign
    (l : Ports u → A) (r : OrderedVariablePorts degree → A) (sign : A → Bool)
    (h : ∀ a, Nat.card {k // l k = a} = Nat.card {j // r j = a}) (i : Ports u) :
    (inventoryOfBalancedWords degree l r sign h i).2 = sign (l i) :=
  congrArg sign (balancedSocketEquiv_color l r h i)


/-- Explicit paper-factory entry for a fixed pair of balanced typed word
tables. `hfit` is the ordinary density fit after any isolate deletion. -/
def paperFactoryOfBalancedWords {α : ℝ} [NeZero u] (hα : 0 < α)
    (l : Ports u → A) (r : OrderedVariablePorts degree → A) (sign : A → Bool)
    (h : ∀ a, Nat.card {k // l k = a} = Nat.card {j // r j = a})
    (hfit : (Fintype.card V : ℝ) * α ≤ u) : PaperFactory α := by
  let c : Fin (u*3) → A := l ∘ finProdFinEquiv.symm
  let : Nonempty (LiveMacroColour c) := ⟨liveMacroColour c ⟨0,Nat.mul_pos (NeZero.pos u) (by decide)⟩⟩
  exact repeatedWordFactory hα (fixedBalancedGarden c) (inventoryOfBalancedWords degree l r sign h) hfit

end TrueInventory

end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.balancedSocketEquiv_color
#print axioms Response.SATModel.CensusReturn.fixedBalancedGarden
#print axioms Response.SATModel.CensusReturn.inventoryOfBalancedWords_signedOwnerProfile

#print axioms Response.SATModel.CensusReturn.paperFactoryOfBalancedWords

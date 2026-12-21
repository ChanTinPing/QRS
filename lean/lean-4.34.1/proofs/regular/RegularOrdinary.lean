module

public import RegularCircuitLaw
public import RegularLongCount
public import RegularPairLimit
@[expose] public section

/-! All ordinary cycle inputs to the pairing-space colourability criterion.
The observable counts distinct socket tours modulo starting point and
direction, with loops and double edges counted by the actual short sets. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit


variable {d : ℕ} (τ : (n : ℕ) → socket n d → socket n d)

def tours (m n : ℕ) (σ : Config d n) : Fin m → ℕ :=
  occurrences (τ n) (fun i : Fin m => longPins n d i.val) σ

theorem ordinary (hd : 0 < d)
    (pairs : ∀ᶠ n in admissible d, Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i) :
    ordinaryMoments τ (tours τ) := by
  intro m
  let L : Fin 2 ⊕ Fin m → ℕ := Sum.elim (fun i => i.val+1) (fun i => i.val+3)
  let r : Fin 2 ⊕ Fin m → ℝ := Sum.elim
    (fun i => cycleRate ((d:ℝ)-1) i.val) (fun i => cycleRate ((d:ℝ)-1) (i.val+2))
  let C (n : ℕ) : Families (Fin 2 ⊕ Fin m) n d :=
    Sum.elim (shortPins n d) (fun i => longPins n d i.val)
  have hl (i) : 0 < L i := by cases i <;> simp [L]
  have hi : Function.Injective L := by
    intro i j
    cases i <;> cases j <;> simp [L,Fin.ext_iff] <;> omega
  have hc (n i) : ∀ P ∈ C n i, Circuit P ∧ P.card = L i := by
    cases i with
    | inl i => exact short_circuit i
    | inr i => exact fun P h => ⟨long_circuit i.val P h,long_size i.val P h⟩
  have hf (n i) : ∀ P ∈ C n i, ∀ e ∈ P,
      e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2) := by
    cases i with
    | inl i => exact short_forward i
    | inr i => exact long_forward i.val
  have count (n i) (s : Finset (Fin n)) :
      (((C n i).filter fun P => Disjoint (vertices P) s).card : ℝ) =
        fresh (L i) (n-s.card) * ((d:ℝ)^(L i) * r i) := by
    cases i with
    | inl i => exact short_avoiding i s
    | inr i => exact long_count d i.val s
  intro s k
  refine (circuit_law τ hd pairs C L r hl hi hc hf count s k).congr' ?_
  filter_upwards [pairs] with n hn
  refine sum_congr rfl fun σ _ => congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
  have he : occurrences (τ n) (C n) σ i =
      Sum.elim (short (mate (τ n) σ)) (tours τ m n σ) i := by
    cases i with
    | inl i => exact short_occurrences _ _ hn.1 i
    | inr i => rfl
  rw [he]

/-- Joint point probabilities conditional on simplicity. -/
theorem conditional_cycles (hd : 0 < d)
    (pairs : ∀ᶠ n in admissible d, Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i)
    {m : ℕ} (x : Fin m → ℕ) :
    Tendsto (fun n => cell (restricted τ n) (tours τ m n) x / ∑ σ, restricted τ n σ)
      (admissible d) (𝓝 (atom (fun i : Fin m => cycleRate ((d:ℝ)-1) (i.val+2)) x)) := by
  have hl := short_limit τ (tours τ m) pairs (ordinary τ hd pairs m) x
  have he : (∑ j ∈ range 2, cycleRate ((d:ℝ)-1) j) = ((d:ℝ)^2-1)/4 := by
    simp [sum_range_succ,cycleRate]
    ring
  rw [he] at hl
  have h := hl.div (simple_probability τ hd pairs) (exp_pos _).ne'
  rwa [mul_div_cancel_left₀ _ (exp_pos _).ne'] at h

theorem base_ordinary (d : ℕ) (hd : 0 < d) :
    ordinaryMoments (basePairing d) (tours (basePairing d)) :=
  ordinary _ hd (base_pairs d)

#print axioms base_ordinary
#print axioms conditional_cycles
end Response.Regular.PairingLimit

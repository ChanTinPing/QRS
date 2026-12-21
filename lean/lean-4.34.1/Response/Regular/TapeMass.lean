module

public import Response.Regular.TapeSwitch
public import Response.Regular.ReversalEstimate
@[expose] public section

open Finset Real Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular
variable {E V C : Type} {d : ℕ} [Fintype C] [LinearOrder C] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype V]
    (φ : E × Bool ≃ V × Fin (d+1)) (A : Finset (StarTape V C (d+1)))

theorem tape_card {x : StarTape V C (d+1)} (hx : x ∈ A) :
    ((tapeClass (outcomes φ A) (tapeNet φ) idSocket tapeOut x).card:ℝ) =
    ∑ σ : Perm (E × Bool), compatible Prod.swap ((tapePort x ∘ φ) ∘ σ) := by
  have e : (tapeClass (outcomes φ A) (tapeNet φ) idSocket tapeOut x).card =
      (univ.filter fun σ => pairedTape φ σ x).card := by
    refine card_bij (fun o _ => o.1) ?_ ?_ ?_
    · intro o ho
      exact mem_filter.mpr ⟨mem_univ _,((tape_member φ A _ _).mp ho).2.2⟩
    · intro o ho z hz h
      exact Prod.ext h (((tape_member φ A _ _).mp ho).1.trans
        ((tape_member φ A _ _).mp hz).1.symm)
    · intro σ hσ
      exact ⟨(σ,x),(tape_member φ A _ _).mpr ⟨rfl,hx,(mem_filter.mp hσ).2⟩,rfl⟩
  rw [e,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Function.comp_assoc,tape_compatible]
  split <;> simp

theorem tape_star_eq (p : ℝ) {x : StarTape V C (d+1)} (hx : viable x) :
    (∏ v, starLaw p (x v)) =
    (∏ i, plantedLetter C p ((tapePort x ∘ φ) i).1) /
      Z p (Fintype.card C) (d+1) ^ Fintype.card V := by
  have e : (∏ i, plantedLetter C p ((tapePort x ∘ φ) i).1) =
      ∏ i, plantedLetter C p (tapePort x i).1 :=
    Equiv.prod_comp φ (fun i => plantedLetter C p (tapePort x i).1)
  rw [e,Fintype.prod_prod_type]
  simp only [starLaw,hx _,↓reduceIte,prod_div_distrib,prod_const,card_univ]
  rfl

def plantingMass (E V C : Type) [Fintype E] [DecidableEq E] [Fintype V] [Fintype C]
    (d : ℕ) (p : ℝ) :=
  q p (Fintype.card C)^Fintype.card E / Fintype.card (Perm (E × Bool)) /
    Z p (Fintype.card C) d ^ Fintype.card V

def upperPorts (φ : E × Bool ≃ V × Fin (d+1)) (p δ : ℝ) (x : StarTape V C (d+1)) :=
  ∃ l : Probe.Law (Option C × Option C), Typical (E × Bool) l (histogram (tapePort x ∘ φ)) ∧
    ∀ a, l.w a * q p (Fintype.card C) ≤ exp δ * (plantedLetter C p a.1 * plantedLetter C p a.2)

theorem tape_mass {x : StarTape V C (d+1)} (hx : x ∈ A) (ok : viable x)
    {p δ : ℝ} (hl : ∀ c, 0 < plantedLetter C p c) (hq : 0 < q p (Fintype.card C))
    (hz : 0 < Z p (Fintype.card C) (d+1)) (bound : upperPorts φ p δ x) :
    (∑ _ ∈ tapeClass (outcomes φ A) (tapeNet φ) idSocket tapeOut x,
       plantingMass E V C (d+1) p) ≤ tapeError E (Option C) δ * ∏ v, starLaw p (x v) := by
  obtain ⟨l,typ,cap⟩ := bound
  have t := reversal_probability _ hl hq (tapePort x ∘ φ) l typ cap
  rw [sum_const,nsmul_eq_mul,tape_card φ A hx,tape_star_eq φ p ok]
  refine le_trans ?_ (le_trans
    (div_le_div_of_nonneg_right t (pow_nonneg hz.le (Fintype.card V))) ?_)
  · unfold plantingMass shuffled
    exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

end Response.Regular

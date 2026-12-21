module

public import CriticalQueryActualLateNativeCyclicPGWCanonical
public import CriticalQueryActualLateNativeCyclicPGWAtomAlgebra
public import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section

/-! Bounds a finite clean labelled atom by a combinatorial fibre cardinality.
All chronological label placements here are restrictions of the same
uniform full permutation, not independent permutations of child batches. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem native_pgw_ordered_placement_atom {r k : ℕ} (e : Fin k↪Fin r)
    [Fintype (Fin k↪Fin r)] [Nonempty (Fin k↪Fin r)] (f : Fin k↪Fin r) :
    eventProb (uniformFinite (Equiv.Perm (Fin r))) (fun σ=>e.trans σ.toEmbedding=f)
      = (1:ℝ)/(r.descFactorial k:ℝ) := by
  rw [←forest_planted_map_mass_event,forest_uniform_perm_subplacement]
  change (1:ℝ)/(Fintype.card (Fin k↪Fin r):ℝ)=_
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]

def nativePgwDecorationCode {V : Type*} (S : Finset V) (c : V→ℕ) :=
  ∀ x : ↥S,Equiv.Perm (Fin (c x.val))

instance native_pgw_decoration_code_fintype {V : Type*} (S : Finset V) (c : V→ℕ) :
    Fintype (nativePgwDecorationCode S c) := inferInstanceAs
      (Fintype (∀ x : ↥S,Equiv.Perm (Fin (c x.val))))

theorem native_pgw_decoration_code_card {V : Type*} (S : Finset V) (c : V→ℕ) :
    Fintype.card (nativePgwDecorationCode S c)=∏ x∈S,(c x).factorial := by
  change Fintype.card (∀ x : ↥S,Equiv.Perm (Fin (c x.val)))=_
  rw [Fintype.card_pi]
  simp only [Fintype.card_perm,Fintype.card_fin]
  exact prod_attach S (fun x=>(c x).factorial)

set_option maxHeartbeats 2800000 in
theorem native_pgw_labelled_atom_from_fibre
    {V Ω O : Type*} [Fintype Ω] [Fintype O] (S : Finset V) (c : V→ℕ)
    (P : FiniteLaw Ω) (F : Ω→Prop) (r t : ℕ) (μ : ℝ) (hμ : 0≤μ)
    (hr : S.card≤r)
    (hCode : {w : Ω // F w}↪O×nativePgwDecorationCode S c)
    (hMass : ∀ w,F w→
      P.mass w≤(Real.exp (-μ))^S.card*μ^(S.card-t)/
        ((r.descFactorial S.card:ℝ)*(∏ x∈S,((c x).factorial:ℝ)))) :
    eventProb P F≤(Fintype.card O:ℝ)*
      ((Real.exp (-μ))^S.card*μ^(S.card-t)/(r.descFactorial S.card:ℝ)) := by
  classical
  let A := {w : Ω // F w}
  let D := (r.descFactorial S.card:ℝ)
  let C := ∏ x∈S,((c x).factorial:ℝ)
  let a := (Real.exp (-μ))^S.card*μ^(S.card-t)
  have hD : 0<D := by
    have hN : r.descFactorial S.card≠0 := fun h=>(not_lt_of_ge hr) (Nat.descFactorial_eq_zero_iff_lt.mp h)
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hC : 0<C := prod_pos (fun x _=>Nat.cast_pos.mpr (Nat.factorial_pos (c x)))
  have hCard := Fintype.card_le_of_injective hCode hCode.injective
  rw [Fintype.card_prod,native_pgw_decoration_code_card] at hCard
  have hCast : (Fintype.card A:ℝ)≤(Fintype.card O:ℝ)*C := by
    unfold C A
    exact_mod_cast hCard
  unfold eventProb
  change (∑ w,if F w then P.mass w else 0)≤_
  calc
    _ = ∑ w : A,P.mass w.val := by
      rw [←sum_filter]
      have hUniv : (univ : Finset A)=(univ : Finset Ω).subtype F := by
        ext w
        simp [w.property]
      rw [hUniv,Finset.sum_subtype_eq_sum_filter]
    _ ≤ ∑ _ : A,a/(D*C) := sum_le_sum (fun w _=>hMass w.val w.property)
    _ = (Fintype.card A:ℝ)*(a/(D*C)) := by simp [nsmul_eq_mul]
    _ ≤ ((Fintype.card O:ℝ)*C)*(a/(D*C)) := mul_le_mul_of_nonneg_right hCast (by positivity)
    _ = _ := by
      change _=(Fintype.card O:ℝ)*(a/D)
      field_simp
      ring

#print axioms native_pgw_ordered_placement_atom
#print axioms native_pgw_labelled_atom_from_fibre
end
end JSP960.CriticalQuery.FixedSample


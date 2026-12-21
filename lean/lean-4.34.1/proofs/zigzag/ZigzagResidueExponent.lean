module

public import ZigzagCrossExponent
@[expose] public section

/-! Identify each subtracted term with the effective exponent of the
corresponding individual residue, on the same ambient graph. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue
variable {n b : ℕ} {P Q : Finset (Block n)} {V V' : Block n}

theorem single_effective (p : ∀ U ∈ P, U ⊆ V)
    (pd : (P : Set (Block n)).PairwiseDisjoint id) (pc : ∀ D ∈ P, D.card ≤ b)
    (hb : 2 ≤ b) (θ β : ℝ) :
    let z := 1-exp (-β)
    let t := θ/2 + edgePrice b V.card z
    taggedEffectiveExponent (internal P) (patch (inside V) θ) (residueTagProb (b:=b) V β) =
      residueBase P V b β z t := by
  intro z t
  have hf := forcedTags_pair pd pd pc pc hb
  simp only [Finset.union_self] at hf
  have htop (D : Block n) (h : D ∈ P.filter (fun U => U.card = b)) : D ⊆ V :=
    p D (mem_filter.mp h).1
  have ht (s : Label n b) : 1-exp (-residueTagProb V β s) = residueTagProb V z s := by
    unfold residueTagProb
    split <;> simp [z]
  let I := fairEdgeIntensity (b:=b) (residueTagProb V z)
  have e1 (e : Fin n × Fin n) (h : e ∈ internal P) :
      patch (inside V) θ e/2 + I e = t := by
    simp only [I,fairEdgeIntensity_residue V z e hb,patch,ite_eq_left (internal_within p h)]
    rfl
  have e2 (e : Fin n × Fin n) :
      (patch (inside V) θ e + 2*I e)^2 = patch (inside V) (4*t^2) e := by
    unfold I
    rw [fairEdgeIntensity_residue V z e hb]
    unfold patch t edgePrice
    split <;> ring
  unfold taggedEffectiveExponent
  simp only [ht]
  rw [forced_residue_sum,hf,filter_true_of_mem htop,fairIntensity_residue,
    sum_congr rfl e1,sum_const,nsmul_eq_mul,sum_congr rfl (fun e _ => e2 e),
    sum_patch_subset (inside_subset V)]
  unfold residueBase topBlocks
  ring

theorem cross_relative (p : ∀ U ∈ P, U ⊆ V) (q : ∀ U ∈ Q, U ⊆ V')
    (pd : (P : Set (Block n)).PairwiseDisjoint id) (qd : (Q : Set (Block n)).PairwiseDisjoint id)
    (pc : ∀ D ∈ P, D.card ≤ b) (qc : ∀ D ∈ Q, D.card ≤ b)
    (hv : V.card = V'.card) (hb : 2 ≤ b) (θ β : ℝ) :
    let z := 1-exp (-β)
    let t := θ/2 + edgePrice b V.card z
    let u := edgePrice b (V ∩ V').card (z^2)
    taggedEffectiveExponent (internal P ∪ internal Q) (crossField V V' θ)
        (crossTag (b:=b) V V' β) -
      taggedEffectiveExponent (internal P) (patch (inside V) θ) (residueTagProb (b:=b) V β) -
      taggedEffectiveExponent (internal Q) (patch (inside V') θ) (residueTagProb (b:=b) V' β) =
      residueInteraction P Q V V' b β z t u := by
  intro z t u
  rw [single_effective p pd pc hb,single_effective q qd qc hb,← hv]
  exact cross_effective p q pd qd pc qc hv hb θ β

#print axioms cross_relative
end Response.Zigzag.Replica.FibreRepair

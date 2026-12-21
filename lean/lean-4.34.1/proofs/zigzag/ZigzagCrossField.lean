module

public import ZigzagCrossEdgeForm
@[expose] public section

/-! Effective field on equal-size residues with different vertex sets. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue
variable {n b : ℕ} {P Q : Finset (Block n)} {V V' : Block n}

theorem internal_within (h : ∀ U ∈ P, U ⊆ V) : internal P ⊆ inside V := by
  intro e he
  obtain ⟨D,hd,he⟩ := mem_biUnion.mp he
  have hs := inside_inter D V
  rw [inter_eq_left.mpr (h D hd)] at hs
  exact (inter_eq_left.mp hs.symm) he

def edgePrice (b m : ℕ) (z : ℝ) := z*((m-2).choose (b-2):ℝ)/(2:ℝ)^(b.choose 2)

def crossField (V V' : Block n) (θ : ℝ) (e : Fin n × Fin n) :=
  patch (inside V) θ e + patch (inside V') θ e

theorem effective_cross (hv : V.card = V'.card) (hb : 2 ≤ b) (θ β : ℝ)
    (e : Fin n × Fin n) :
    let z := 1-exp (-β)
    let t := θ/2 + edgePrice b V.card z
    let u := edgePrice b (V ∩ V').card (z^2)
    crossField V V' θ e/2 + fairEdgeIntensity (b:=b) (crossProb V V' β) e =
      jointField (inside V) (inside V') t u e := by
  intro z t u
  rw [crossIntensity_edge V V' β e hb]
  unfold crossField jointField t u edgePrice z throughEdge patch
  rw [inside_inter,← hv]
  split_ifs <;> ring

theorem effective_cross_sums (p : ∀ U ∈ P, U ⊆ V) (q : ∀ U ∈ Q, U ⊆ V')
    (hv : V.card = V'.card) (hb : 2 ≤ b) (θ β : ℝ) :
    let R := internal P ∪ internal Q
    let g := (internal P ∩ internal Q).card
    let w := (((internal P ∩ inside V').card:ℝ)+(internal Q ∩ inside V).card)
    let z := 1-exp (-β)
    let t := θ/2 + edgePrice b V.card z
    let u := edgePrice b (V ∩ V').card (z^2)
    let I := fairEdgeIntensity (b:=b) (crossProb V V' β)
    (∑ e ∈ R, (crossField V V' θ e/2 + I e)) =
        (((internal P).card:ℝ) + (internal Q).card)*t + (w-2*g)*t - (w-g)*u ∧
      (∑ e ∈ ER.pairs n, (crossField V V' θ e + 2*I e)^2)/8 =
        (((inside V).card:ℝ)+(inside V').card)*t^2/2 +
        ((inside (V ∩ V')).card:ℝ)*(t^2-2*t*u+u^2/2) := by
  intro R g w z t u I
  have h (e : Fin n × Fin n) : crossField V V' θ e/2 + I e =
      jointField (inside V) (inside V') t u e := effective_cross hv hb θ β e
  have h' (e : Fin n × Fin n) : crossField V V' θ e + 2*I e =
      2*jointField (inside V) (inside V') t u e := by rw [← h]; ring
  simp_rw [h,h',inside_inter]
  exact ⟨forced_joint (internal_within p) (internal_within q) t u,
    joint_square (inside_subset V) (inside_subset V') t u⟩

#print axioms effective_cross_sums
end Response.Zigzag.Replica.FibreRepair

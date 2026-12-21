module

public import ZigzagTransPaid
public import ZigzagTransTest
@[expose] public section
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {c j x f L : ℕ} {Z : Finset (Label n (c+1))} {Q : Finset (Block n)}
  {W : Block n} {η : ℝ}


def oriented (Z : Finset (Label n (c+1))) (V W : Block n) (P Q : Finset (Block n))
    (x f : ℕ) (η : ℝ) :=
  (2:ℝ)^((internal P ∩ internal Q) \ Zigzag.holes Z).card *
    exp (centered V W x f - 2*score P W x f + η)

theorem sector_free (Z : Finset (Label n (c+1))) (P : Finset (Block n))
    (hq : Q ∈ parts V (c+1) k) :
    (internal P ∩ internal Q) \ Zigzag.holes Z =
      (internal P ∩ internal Q) \ sector Z V := by
  ext e
  simp only [mem_sdiff,sector,mem_inter]
  exact ⟨fun h => ⟨h.1,fun a => h.2 a.1⟩,fun h => ⟨h.1,fun a => h.2 ⟨a,contained hq h.1.2⟩⟩⟩

set_option maxHeartbeats 800000 in
theorem short_inner (h : Wide n) (r : ShortTest n x c j η)
    (p : Placement V Q (sector Z V) (c+1) k) (sup : Supports Z V Q)
    (ht : 3*tolerance n ≤ 1/2) (hs : exp (-η) ≤ 1-3*tolerance n)
    (ho : overhead n (c+1) ≤ η)
    (hp : OnResidue P W x c j f) (hq : OnResidue Q V x c j f)
    (Ω : Finset (Equiv.Perm V)) (sub : Ω ⊆ sites Z V Q)
    (occ : ∀ σ ∈ Ω, cellOccupancy (crossCells V P Q σ) ≤ crossLimit x) :
    (∑ σ ∈ Ω, siteMass Z Q σ * oriented Z W V P (rename σ.symm Q) x f η) ≤
      exp (centered W V x f - score P V x f)*exp (4*η) := by
  have y := weighted_common h p hp hq r.size r.room r.bulked r.fits r.small Ω
    (fun _ hs => sites_good (sub hs)) occ
  have eq (σ : Equiv.Perm V) := sector_free Z P (Slots.legal σ.symm p.part)
  rw [site_eval,div_le_iff₀ (sup.positive ht)]
  simp only [oriented,eq,← mul_assoc,← sum_mul]
  refine (mul_le_mul_of_nonneg_right y (exp_pos _).le).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mass_scale sup hs) (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [mul_comm (keptMass _ _ _ _),← mul_assoc,mul_right_comm _ (keptMass _ _ _ _)]
  apply mul_le_mul_of_nonneg_right _ (sup.positive ht).le
  rw [← exp_add,← exp_add,← exp_add]
  apply exp_le_exp.mpr
  unfold score
  linarith only [r.err,ho]

#print axioms short_inner

end Response.Zigzag.Replica.FibreRepair.Transition
end

module

public import ZigzagRepairNextBudget
public import ZigzagCrossMass
@[expose] public section

/-! Single and pair masses in VII are the first two expectations of a
fresh proper term before truncation. The edge-centering factors cancel
between the numerator and denominator of the conditional density. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

def paidTerm (F : ER.Edges n) (η : EdgeField n) (γ : Label n b → ℝ) (G : Graph n) : ℝ :=
  exp (-(∑ e ∈ ER.pairs n, η e)/2) *
    (fieldTerm F η G * tagPenalty univ (fun s => inside s.val) γ G)

theorem paidTerm_mean (F : ER.Edges n) (η : EdgeField n) (γ : Label n b → ℝ) :
    finiteMean (paidTerm F η γ) = taggedGraphMass F η univ γ := by
  unfold finiteMean paidTerm taggedGraphMass
  rw [← mul_sum]

theorem paidTerm_pair (F H : ER.Edges n) (η ξ : EdgeField n) (γ ω : Label n b → ℝ)
    (G : Graph n) :
    paidTerm F η γ G * paidTerm H ξ ω G =
      paidTerm (F ∪ H) (fun e => η e + ξ e) (fun s => γ s + ω s) G := by
  unfold paidTerm
  rw [← fieldTerm_mul,sum_add_distrib,neg_add,add_div,exp_add]
  simp only [tagPenalty,add_mul,sum_add_distrib,neg_add,exp_add]
  ring

def patchTerm (P : Finset (Block n)) (V : Block n) (b : ℕ) (θ β : ℝ) :=
  paidTerm (internal P) (patch (inside V) θ) (residueTagProb (b:=b) V β)

/-- Center the edge count and leave the independent-set count uncentered. -/
def patchWeight (V : Block n) (b : ℕ) (θ β : ℝ) :=
  sparseWeight V b θ β ((inside V).card/2) 0

theorem patchTerm_eq (P : Finset (Block n)) (V : Block n) (b : ℕ) (θ β : ℝ) (G : Graph n) :
    patchTerm P V b θ β G = if Disjoint G.val (internal P) then patchWeight V b θ β G else 0 := by
  have mark : (∑ s : Label n b, residueTagProb V β s * Zigzag.miss (inside s.val) G) =
      ((residualIndependentSets V b G).card:ℝ)*β := by
    calc
      _ = ∑ s : Label n b, if s.val ⊆ V ∧ Disjoint G.val (inside s.val) then β else 0 := by
        refine sum_congr rfl fun s _ => ?_
        unfold residueTagProb Zigzag.miss
        by_cases hv : s.val ⊆ V <;> by_cases hd : Disjoint G.val (inside s.val) <;> simp [hv,hd]
      _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
  unfold patchTerm paidTerm fieldTerm tagPenalty Zigzag.miss
  rw [sum_patch_subset (inside_subset V),sum_patch]
  unfold Zigzag.miss at mark
  rw [mark]
  by_cases h : Disjoint G.val (internal P)
  · rw [ite_eq_left h,ite_eq_left h,one_mul,← exp_add,← exp_add]
    unfold patchWeight sparseWeight
    congr 1
    ring
  rw [ite_eq_right h,ite_eq_right h,zero_mul,zero_mul,mul_zero]

def patchDensity (P : Finset (Block n)) (V : Block n) (b : ℕ) (θ β : ℝ) (G : Graph n) :=
  patchTerm P V b θ β G / singleMass P V b θ β

theorem patchTerm_mean (P : Finset (Block n)) (V : Block n) (b : ℕ) (θ β : ℝ) :
    finiteMean (patchTerm P V b θ β) = singleMass P V b θ β :=
  paidTerm_mean _ _ _

theorem patchTerm_joint (P Q : Finset (Block n)) (V V' : Block n) (b : ℕ) (θ β : ℝ) :
    finiteMean (fun G => patchTerm P V b θ β G * patchTerm Q V' b θ β G) =
      doubleMass P Q V V' b θ β := by
  simp only [patchTerm,paidTerm_pair]
  exact paidTerm_mean _ _ _

theorem patchDensity_joint (P Q : Finset (Block n)) (V V' : Block n) (b : ℕ) (θ β : ℝ) :
    finiteMean (fun G => patchDensity P V b θ β G * patchDensity Q V' b θ β G) =
      doubleMass P Q V V' b θ β / (singleMass P V b θ β * singleMass Q V' b θ β) := by
  rw [← patchTerm_joint]
  simp only [patchDensity,finiteMean,div_mul_div_comm,← sum_div]
  ring

theorem patchDensity_bias (P : Finset (Block n)) (V : Block n) (b : ℕ) (θ β : ℝ) (G : Graph n) :
    patchDensity P V b θ β G =
      Fintype.card (Graph n) * properBias (internal P) (patchWeight V b θ β) G := by
  rw [patchDensity,← patchTerm_mean,finiteMean,div_div_eq_mul_div]
  simp only [patchTerm_eq,properBias]
  ring

#print axioms patchDensity_bias
#print axioms patchDensity_joint

end Response.Zigzag.Replica.FibreRepair

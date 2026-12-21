module

public import ZigzagCrossWindow
@[expose] public section

/-! The common graph law gives positive mass to every finite placement.
Single and paired field and tag bounds hold on the same ambient graph. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue
variable {n b : ℕ}

theorem graphMass_pos (R : ER.Edges n) (θ : EdgeField n) (γ : Label n b → ℝ) :
    0 < taggedGraphMass R θ univ γ := by
  let empty : Graph n := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have term : 0 < fieldTerm R θ empty*tagPenalty univ (fun U : Label n b => inside U.val) γ empty := by
    unfold empty fieldTerm Zigzag.miss tagPenalty
    simp only [disjoint_empty_left,ite_true,one_mul]
    positivity
  have s := term.trans_le (single_le_sum (f:=fun G : Graph n => fieldTerm R θ G*
    tagPenalty univ (fun U : Label n b => inside U.val) γ G)
    (fun G _ => by unfold fieldTerm Zigzag.miss tagPenalty; positivity) (mem_univ empty))
  unfold taggedGraphMass
  positivity

theorem field_size (V : Block n) {θ η : ℝ} (h : 2*|θ| ≤ η) (e : Fin n × Fin n) :
    |patch (inside V) θ e| ≤ η/2 := by
  unfold patch
  split
  · linarith only [h]
  rw [abs_zero]
  linarith only [h,abs_nonneg θ]

theorem tag_size (V : Block n) {β z : ℝ} (h : 2*β ≤ z) (hp : 0 ≤ β) (s : Label n b) :
    0 ≤ residueTagProb V β s ∧ residueTagProb V β s ≤ z/2 := by
  unfold residueTagProb
  split <;> constructor <;> linarith only [h,hp]

theorem tag_discount {γ z : ℝ} (h : γ ≤ z) : 1-exp (-γ) ≤ z := by
  linarith only [add_one_le_exp (-γ),h]

def singleMass (P : Finset (Block n)) (V : Block n) (b : ℕ) (θ β : ℝ) :=
  taggedGraphMass (internal P) (patch (inside V) θ) univ (residueTagProb (b:=b) V β)

def doubleMass (P Q : Finset (Block n)) (V V' : Block n) (b : ℕ) (θ β : ℝ) :=
  taggedGraphMass (internal P ∪ internal Q) (crossField V V' θ) univ (crossTag (b:=b) V V' β)

theorem single_mass_window {x b : ℕ → ℕ} {zmax ηmax : ℕ → ℝ} {a p : ℝ}
    (h : Peak x b a) (hz : OrderAt x zmax p) (hη : OrderAt x ηmax (-1)) (ha : 6/5 < a)
    (pneg : p < 0) (phase : a+p < 6/5) (close : a+2*p < 1) (triple : 2*a+3*p < 2)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (P : Finset (Block (x i))) (V : Block (x i)) (θ β : ℝ),
      (P : Set (Block (x i))).PairwiseDisjoint id → (∀ D ∈ P, D.card ≤ b i) →
      2*|θ| ≤ ηmax i → 0 ≤ β → 2*β ≤ zmax i →
      taggedEffectiveExponent (internal P) (patch (inside V) θ) (residueTagProb (b:=b i) V β) ≤
        log (singleMass P V (b i) θ β) + ε := by
  filter_upwards [single_taggedGraphMass_window h hz hη ha pneg phase close triple
    (show (0:ℝ)<1 by norm_num) ep] with i law P V θ β pd pc ht hp hb
  have hf (e : Fin (x i) × Fin (x i)) (_ : e ∈ ER.pairs (x i)) :
      |patch (inside V) θ e| ≤ ηmax i :=
    (field_size V ht e).trans (by linarith only [ht,abs_nonneg θ])
  have hg (s : Label (x i) (b i)) :
      0 ≤ residueTagProb V β s ∧ 1-exp (-residueTagProb V β s) ≤ zmax i := by
    obtain ⟨hn,hu⟩ := tag_size V hb hp s
    exact ⟨hn,tag_discount (by linarith only [hu,hp,hb])⟩
  have h₁ := law P pd pc (by simpa only [one_mul] using internal_card_bound pd pc)
    (b i) (by simp) (internal_degree_bound pd pc) _ _ hf hg
  unfold singleMass
  linarith only [(abs_le.mp h₁).1]

#print axioms single_mass_window
end Response.Zigzag.Replica.FibreRepair

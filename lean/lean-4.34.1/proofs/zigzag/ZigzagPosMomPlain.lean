module

public import ZigzagPosMomCountLaw
public import ZigzagRepairTransfer
@[expose] public section

/-! The ordinary count lives in the very same family of layouts.
Its law on the finite graph space serves as the comparison measure. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b : ℕ}

def plain (x b : ℕ) : Mark x b := ⟨∅,fun _ => 0,fun _ => 0,0⟩

def Y (b : ℕ) (G : Graph x) :=
  ((∑ s : Label x b, Zigzag.miss (inside s.val) G)-expected x b)/√(expected x b)

def tail (x b : ℕ) (z : ℝ) := finiteMean (fun G : Graph x => step z (Y b G))

theorem emptyCount (x : ℕ) (hb : 3 ≤ b) : forceCount b (∅ : ER.Edges x) = 0 := by
  unfold forceCount forcedTags
  rw [card_eq_zero,filter_eq_empty_iff]
  intro s _ hs
  have he := card_le_card hs
  rw [inside_size,(mem_powersetCard.mp s.property).2,card_empty] at he
  have e := Nat.choose_mono 2 hb
  norm_num at e
  omega

theorem plain_layout (x : ℕ) (hb : 3 ≤ b) {Z Θ : ℝ} (hz : 0 ≤ Z) (he : 0 ≤ Θ) :
    Layout false (plain x b).forced (plain x b).field (plain x b).tag Z Θ := by
  unfold plain
  refine ⟨empty_subset _,?_,?_,?_,?_,?_,?_⟩
  · simp only [card_empty,Nat.cast_zero]
    positivity
  · intro v
    simp [forcedDegree]
  · intro _
    exact ⟨∅,by simp,by simp,by simp [internal]⟩
  · exact fun _ _ => by simpa using he
  · exact fun _ => ⟨le_rfl,by simpa [probTag] using hz⟩
  · simp only [fairIntensity,fairTagged,probTag,neg_zero,exp_zero,sub_self,zero_div,
      sum_const_zero,pad,Bool.false_eq_true,ite_false,emptyCount _ hb,Nat.cast_zero,abs_zero]
    unfold driftCap
    positivity

theorem plain_term (G : Graph x) (b : ℕ) : term false (plain x b) G = 1 := by
  simp [term,plain,MarkedTerm.weight,fieldTerm,Zigzag.miss,tagPenalty]

theorem plain_ev (x : ℕ) (hb : 3 ≤ b) (z : ℝ) :
    (graphLaw false (plain x b) hb).ev (step z) = tail x b z := by
  rw [graphLaw_apply]
  simp only [plain_term,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rfl

theorem law_tail_bounds (P : Law) (z : ℝ) : P.ev (step z) ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rw [← P.const 0]
    apply P.mono
    intro y
    unfold step
    split <;> norm_num
  rw [← P.unit]
  apply P.mono
  intro y
  unfold step
  split <;> norm_num

theorem law_tail_anti (P : Law) : Antitone (fun z => P.ev (step z)) := by
  intro y z yz
  apply P.mono
  intro t
  unfold step
  split_ifs <;> linarith

end CountGate

end Response.Zigzag.Replica.FibreRepair

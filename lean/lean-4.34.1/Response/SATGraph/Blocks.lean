module

public import Response.SATGraph.Frozen
public import Response.SATGraph.Thinning
@[expose] public section

/-!
# The actual blocked experiment

At a split into two nonempty blocks, all labels are retained. Optimizing
a disjoint sum of clause landscapes is additive. Iterating the two-block
experiment consequently requires only the two marginal count laws.
-/

noncomputable section
open Response.ER Response.ER.Probe Response.SATModel
namespace Response.SATGraph

variable {a b n m : ℕ}

def join (E : Landscape a) (D : Landscape b) : Landscape (a+b) := fun σ =>
  E (σ ∘ Fin.castAdd b) + D (σ ∘ Fin.natAdd a)

theorem join_value (E : Landscape a) (D : Landscape b) :
    value (join E D) = value E + value D := by
  have h : ground (join E D) = ground E + ground D := by
    apply le_antisymm
    · obtain ⟨σ,he⟩ := attained E
      obtain ⟨τ,hd⟩ := attained D
      have ha : Fin.append σ τ ∘ Fin.castAdd b = σ := funext (Fin.append_left σ τ)
      have hb : Fin.append σ τ ∘ Fin.natAdd a = τ := funext (Fin.append_right σ τ)
      apply (lowest _ (Fin.append σ τ)).trans
      rw [join,ha,hb,he,hd]
    · obtain ⟨σ,h⟩ := attained (join E D)
      rw [h]
      exact Nat.add_le_add (lowest E _) (lowest D _)
  simp only [value,h,Nat.cast_add]

theorem left_charge (E : Landscape a) (D : Landscape b) (c : Clause a) :
    charge (join E D) (leftLit a b ∘ c) = join (charge E c) D := by
  funext σ
  simp only [charge,join,Function.comp_apply,leftLit,add_assoc]
  rfl

theorem right_charge (E : Landscape a) (D : Landscape b) (c : Clause b) :
    charge (join E D) (rightLit a b ∘ c) = join E (charge D c) := by
  funext σ
  simp only [charge,join,Function.comp_apply,rightLit]
  exact add_left_comm _ _ _

variable [NeZero n]

def run (E : Landscape n) (m : ℕ) : ℝ := (draw (id : Lit n → Lit n))^[m] value E

theorem run_step (E : Landscape n) (m : ℕ) :
    run E (m+1) = avg (uniform (Clause n)) (fun c => run (charge E c) m) := by
  rw [run,Function.iterate_succ_apply']
  rfl

theorem run_law (E : Landscape n) (m : ℕ) :
    run E m = avg (uniform (Formula n m)) (fun F => value (fun σ => violations F σ + E σ)) := by
  induction m generalizing E with
  | zero =>
    have h (F : Formula n 0) (σ : Assignment n) : violations F σ = 0 := by
      simp [violations]
    simp only [h,zero_add,avg_const]
    rfl
  | succ m ih =>
    rw [run_step,uniform_cons (X := Clause n) (m := m)]
    apply congrArg (avg _)
    funext c
    rw [ih]
    apply congrArg (avg _)
    funext F
    apply congrArg value
    funext σ
    change violations F σ + charge E c σ = violations (insertClause c F) σ + E σ
    rw [violations_insert,charge]
    omega

theorem run_zero (n m : ℕ) [NeZero n] : run (fun _ : Assignment n => 0) m = fixedMean n m := by
  rw [run_law,avg_flat]
  simp only [Nat.add_zero]
  rfl

variable [NeZero a] [NeZero b]

theorem blocks_price (m : ℕ) (E : Landscape a) (D : Landscape b) :
    (blockDraw (a := a) (b := b))^[m] value (join E D) =
      thin (fraction a b) m (run E) + thin (fraction b a) m (run D) := by
  induction m generalizing E D with
  | zero => exact join_value E D
  | succ m ih =>
    rw [Function.iterate_succ_apply',blockDraw]
    simp only [draw,left_charge,right_charge,ih,Probe.add,avg_const,
      thin.switch, ← run_step]
    simp only [thin]
    rw [show 1-fraction a b = fraction b a by linarith [fraction_add a b],
      show 1-fraction b a = fraction a b by linarith [fraction_add a b]]
    ring

theorem fixed_split (a b m : ℕ) [NeZero a] [NeZero b] :
    fixedMean (a+b) m ≤ thin (fraction a b) m (fixedMean a) +
      thin (fraction b a) m (fixedMean b) := by
  let E : Landscape a := fun _ => 0
  let D : Landscape b := fun _ => 0
  have he : run E = fixedMean a := funext fun i => run_zero a i
  have hd : run D = fixedMean b := funext fun i => run_zero b i
  rw [← run_zero,← he,← hd,← blocks_price]
  exact split_many m (join E D)

end Response.SATGraph

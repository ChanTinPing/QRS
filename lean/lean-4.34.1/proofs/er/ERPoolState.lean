module

public import ERPoolPalm
@[expose] public section

/-! The state transfer depends only on a single ordered star, with
two different ports selected for the incoming and continuing edges. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe PortPool
open scoped Classical Topology

variable {d : ℝ} {k l : ℕ} {A : Type}

def remaining {n : ℕ} (w : Fin n → PortPool.Letter A k) : Finset (Fin k) :=
  univ.filter (fun c => ∀ b, (w b).incoming ≠ some c)

def state {n : ℕ} (w : Fin n → PortPool.Letter A k) (b : Fin n) : Mark A k :=
  ((w b).tag,remaining w)

def continueAt (rev : A → A) (v : Mark A k → ℝ) (s : Mark A k)
    {n : ℕ} (w : Fin n → PortPool.Letter A k) (b : Fin n) : ℝ :=
  if (w b).tag = rev s.1 ∧ overlap s (state w b)
  then ∑ c ∈ univ.erase b, v (state w c) else 0

def flowAt (rev : A → A) (v : Mark A k → ℝ) (s : Mark A k)
    (u : Z l × Tape l A k) : ℝ :=
  ∑ y, if (u.2 y).tag = rev s.1 ∧ overlap s (ink (block u.1) u.2 y)
    then ∑ x ∈ others (block u.1) y, v (ink (block u.1) u.2 x) else 0

variable (j : Z l) (words : Fin (count j) → Star l A k j)
    (a : Fin (count j)) (b : Fin (j.val+1))

theorem ink_star :
    ink (block j) (starTape j words) ((positions j).symm (a,b)) = state (words a) b := by
  simp only [ink,state,starTape,Equiv.apply_symm_apply,Prod.mk.injEq,true_and]
  ext c
  simp only [missingList,remaining,mem_filter,mem_univ,true_and]
  constructor
  · intro h y
    simpa only [Equiv.apply_symm_apply] using h ((positions j).symm (a,y))
      (by simp [block])
  intro h y hy
  obtain ⟨⟨a',u⟩,rfl⟩ := (positions j).symm.surjective y
  simp only [block,Equiv.apply_symm_apply,Function.Embedding.apply_eq_iff_eq] at hy
  subst a'
  simpa only [Equiv.apply_symm_apply] using h u

theorem others_star (f : Slots (B l) → ℝ) :
    (∑ y ∈ others (block j) ((positions j).symm (a,b)), f y) =
      ∑ c ∈ univ.erase b, f ((positions j).symm (a,c)) := by
  rw [others,sum_filter,← (positions j).symm.sum_comp,Fintype.sum_prod_type,sum_eq_single a]
  · have eq : (univ.erase b) = univ.filter (fun c => c ≠ b) := by ext; simp
    rw [eq,sum_filter]
    simp [block]
  · intro a' _ ne
    simp [block,ne]
  simp

variable [Fintype A] (hd : 0 < d) (π : Stars l A k) (rev : A → A)

def pathMass (f : Mark A k → ℝ) := palm hd π (fun _ w => ∑ b, f (state w b))

def advance (f : Mark A k → ℝ) (s : Mark A k) :=
  palm hd π (fun _ w => ∑ b, continueAt rev f s w b)

def iterate : ℕ → Mark A k → ℝ
  | 0 => fun _ => 1
  | n+1 => fun s => advance hd π rev (iterate n) s / supply hd π s.1

theorem root_mean (v : ℕ → Mark A k → ℝ) (n : ℕ) :
    avg (joint hd (tapes π)) (rootValue v n) =
      2*(B l:ℝ) * pathMass hd π (v n) := by
  unfold pathMass
  apply palm_mean
  intro t w
  rw [rootValue,← (positions t).symm.sum_comp,Fintype.sum_prod_type]
  simp only [ink_star]

theorem flow_mean (f : Mark A k → ℝ) (s : Mark A k) :
    avg (joint hd (tapes π)) (flowAt rev f s) =
      2*(B l:ℝ) * advance hd π rev f s := by
  unfold advance
  apply palm_mean
  intro t w
  rw [flowAt,← (positions t).symm.sum_comp,Fintype.sum_prod_type]
  simp only [others_star,ink_star,continueAt]
  simp only [starTape,Equiv.apply_symm_apply]

#print axioms root_mean
#print axioms flow_mean
end Response.ERLower.Macro

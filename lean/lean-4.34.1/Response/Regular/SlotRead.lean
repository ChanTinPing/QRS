module

public import Response.Regular.SlotFlag
@[expose] public section

open Real Finset Matrix
noncomputable section
namespace Response.Regular.Slot.Read
variable {C : Type} [Fintype C] [LinearOrder C] {v w : Labels C → ℝ} (o : C)

def hard (v : Labels C → ℝ) (i j : C) := v (some i,some j) - v (none,some j)
def soft (v : Labels C → ℝ) (i : C) := v (some i,none) - v (none,none)
def base (v : Labels C → ℝ) (i : C) := v (none,some i) - v (none,none)

def eval (v : Labels C → ℝ) : Labels C → ℝ
  | (some i,some j) =>
    if i = j then v (some i,some j)
    else if i < j then hard v i j + hard v j i else hard v i j - hard v j i
  | (some i,none) => if i = o then ∑ a, soft v a else soft v i - soft v o
  | (none,some i) => if i = o then ∑ a, base v a else base v i - base v o
  | (none,none) => v (none,none)

def linear : (Labels C → ℝ) →ₗ[ℝ] Labels C → ℝ where
  toFun := eval o
  map_add' v w := by
    funext a
    rcases a with ⟨_|i,_|j⟩ <;>
      simp only [eval,hard,base,soft,Pi.add_apply,add_sub_add_comm,Finset.sum_add_distrib] <;>
      split_ifs <;> ring
  map_smul' t v := by
    funext a
    rcases a with ⟨_|i,_|j⟩ <;>
      simp only [eval,hard,base,soft,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
        ← mul_sub,← mul_sum] <;>
      split_ifs <;> ring

def level : Labels C → ℕ
  | (some _,some _) => 0
  | (some _,none) => 1
  | (none,some _) => 2
  | (none,none) => 3

def vanish (v : Labels C → ℝ) (k : ℕ) :=
  ∀ a, level a < k → eval o v a = 0

theorem hard_zero (h : vanish o v 1) (i j : C) (ne : i ≠ j) : hard v i j = 0 := by
  have a := h (some i,some j) (by simp [level])
  have b := h (some j,some i) (by simp [level])
  rcases ne.lt_or_gt with t|t
  · simp only [eval,ne,Ne.symm ne,t,t.not_gt,↓reduceIte] at a b
    linarith
  simp only [eval,ne,Ne.symm ne,t,t.not_gt,↓reduceIte] at a b
  linarith

theorem uniform (u : C → ℝ) (h : ∀ i, (if i = o then ∑ a, u a else u i - u o) = 0) :
    ∀ i, u i = 0 := by
  have e (i) : u i = u o := by
    by_cases t : i = o
    · rw [t]
    exact sub_eq_zero.mp (by simpa [t] using h i)
  have f : (∑ i, u i) = 0 := by simpa using h o
  rw [sum_congr rfl (fun i _ => e i),sum_const,card_univ,nsmul_eq_mul] at f
  let : Nonempty C := ⟨o⟩
  exact fun i => (e i).trans ((mul_eq_zero.mp f).resolve_left (by positivity))

end Response.Regular.Slot.Read

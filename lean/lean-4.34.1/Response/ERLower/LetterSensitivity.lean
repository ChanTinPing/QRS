module

public import Response.ER.Letters
@[expose] public section

/-! One-input effects for actual (not necessarily colour-symmetric)
posterior missing-set tests. -/

open Finset Real Response.ER
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel

variable {k : ℕ}

def absHit (a : Fin k) (s : State k) : ℝ := if a ∈ s then 1 else 0
def doubleHit (a b : Fin k) (s : State k) : ℝ := if a ∈ s ∧ b ∈ s then 1 else 0
def exactOne (b : Fin k) (s : State k) : ℝ := if s = {b} then 1 else 0

theorem E_abs_le (ps : List (Letter k)) (f g : State k → ℝ)
    (h : ∀ s, |f s| ≤ g s) : |E ps f| ≤ E ps g := by
  rw [abs_le]
  constructor
  · have he : E ps (fun s => -g s) = -E ps g := by
      simpa using (linear ps (-1) 0 g g)
    rw [← he]
    exact Channel.mono ps (fun s => (abs_le.mp (h s)).1)
  · exact Channel.mono ps (fun s => (abs_le.mp (h s)).2)

theorem E_erase_difference (ps : List (Letter k)) (p q : Letter k) (f : State k → ℝ) :
    E (p::ps) f-E (q::ps) f =
      ∑ a,(p.p a-q.p a)*E ps (fun s => f (s.erase a)-f s) := by
  have h (s : State k) : Channel.step p f s-Channel.step q f s =
      ∑ a,(p.p a-q.p a)*(f (s.erase a)-f s) := by
    unfold Channel.step
    simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul]
    ring
  have hl : E (p::ps) f-E (q::ps) f =
      E ps (fun s => Channel.step p f s-Channel.step q f s) := by
    simpa [E,sub_eq_add_neg] using (Channel.linear ps 1 (-1) (Channel.step p f) (Channel.step q f)).symm
  rw [hl]
  simp_rw [h]
  rw [sumE]
  apply sum_congr rfl
  intro a _
  simpa using (Channel.linear ps (p.p a-q.p a) 0
    (fun s => f (s.erase a)-f s) f)

theorem E_erase_cost (ps : List (Letter k)) (p q : Letter k) (f : State k → ℝ)
    (g : Fin k → State k → ℝ) (h : ∀ a s, |f (s.erase a)-f s| ≤ g a s) :
    |E (p::ps) f-E (q::ps) f| ≤ ∑ a, |p.p a-q.p a| * E ps (g a) := by
  rw [E_erase_difference]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul]
  exact sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
    (E_abs_le ps _ _ (h a)) (abs_nonneg _))

theorem live_erase_cost {a : Fin k} {s : State k} :
    |live (s.erase a)-live s| ≤ absHit a s := by
  by_cases h : a ∈ s
  · unfold live absHit
    rw [ite_eq_left h]
    split_ifs <;> norm_num
  · rw [erase_eq_of_notMem h]
    simp [absHit,h]

theorem one_erase_cost {a b : Fin k} {s : State k} :
    |exactOne b (s.erase a)-exactOne b s| ≤
      if a=b then absHit a s else doubleHit a b s := by
  by_cases h : a ∈ s
  · by_cases h' : a=b
    · simp only [h',absHit,ite_eq_left (h' ▸ h),exactOne,ite_true]
      split_ifs <;> norm_num
    · by_cases h'' : b ∈ s
      · simp only [ite_eq_right h',doubleHit,h,h'',and_self,ite_true,exactOne]
        split_ifs <;> norm_num
      · have e₁ : s ≠ {b} := fun e => h'' (by rw [e]; simp)
        have e₂ : s.erase a ≠ {b} := fun e => h'' (mem_of_mem_erase (by rw [e]; simp))
        simp [exactOne,doubleHit,h',h'',e₁,e₂]
  · rw [erase_eq_of_notMem h]
    simp [absHit,doubleHit,h]

theorem many_erase_cost {a : Fin k} {s : State k} :
    |many (s.erase a)-many s| ≤ ∑ b ∈ univ.erase a, doubleHit a b s := by
  by_cases h : a ∈ s
  · by_cases hs : 2 ≤ s.card
    · have hne : (s.erase a).Nonempty := by rw [← card_pos,card_erase_of_mem h]; omega
      obtain ⟨b,hb⟩ := hne
      have hsum : 1 ≤ ∑ c ∈ univ.erase a,doubleHit a c s := by
        have e : doubleHit a b s = 1 := by simp [doubleHit,h,(mem_erase.mp hb).2]
        rw [← e]
        exact single_le_sum (f:=fun c => doubleHit a c s) (fun c _ => by unfold doubleHit; split <;> norm_num)
          (mem_erase.mpr ⟨(mem_erase.mp hb).1,mem_univ b⟩)
      refine le_trans ?_ hsum
      unfold many
      split_ifs <;> norm_num
    · have h' : ¬ 2 ≤ (s.erase a).card := by rw [card_erase_of_mem h]; omega
      simp only [many,ite_eq_right hs,ite_eq_right h',sub_self,abs_zero]
      exact sum_nonneg (fun c _ => by unfold doubleHit; split <;> norm_num)
  · rw [erase_eq_of_notMem h]
    simp [doubleHit,h]

def Both (ps : List (Letter k)) (a b : Fin k) := E ps (doubleHit a b)
def Wild (ps : List (Letter k)) := E ps many

theorem change_Z (ps : List (Letter k)) (p q : Letter k) :
    |Channel.Z (p::ps)-Channel.Z (q::ps)| ≤ ∑ a, |p.p a-q.p a| * Channel.A ps a :=
  E_erase_cost ps p q _ _ (fun _ _ => live_erase_cost)

theorem change_X (ps : List (Letter k)) (p q : Letter k) (b : Fin k) :
    |Channel.X (p::ps) b-Channel.X (q::ps) b| ≤
      |p.p b-q.p b| * Channel.A ps b + ∑ a ∈ univ.erase b, |p.p a-q.p a| * Both ps a b := by
  have e := E_erase_cost ps p q (exactOne b) (fun a => if a=b then absHit a else doubleHit a b)
    (fun a s => by simpa only [ite_apply] using (one_erase_cost (a:=a) (b:=b) (s:=s)))
  apply e.trans_eq
  rw [← add_sum_erase _ _ (mem_univ b)]
  simp only [ite_true,Channel.A]
  congr 1
  apply sum_congr rfl
  intro a ha
  simp [ite_eq_right (mem_erase.mp ha).1,Both]

theorem change_Wild (ps : List (Letter k)) (p q : Letter k) :
    |Wild (p::ps)-Wild (q::ps)| ≤
      ∑ a, |p.p a-q.p a| * (∑ b ∈ univ.erase a,Both ps a b) := by
  have e := E_erase_cost ps p q many
    (fun a s => ∑ b ∈ univ.erase a,doubleHit a b s)
    (fun _ _ => many_erase_cost)
  simpa only [Wild, Both,sumE] using e

end Response.ERLower

#print axioms Response.ERLower.change_X
#print axioms Response.ERLower.change_Wild

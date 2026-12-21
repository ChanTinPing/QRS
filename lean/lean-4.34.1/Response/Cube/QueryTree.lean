module

public import Response.Cube.Trials
@[expose] public section

noncomputable section
namespace Response.Cube

/-- A finite short-circuit query. Split nodes also encode revealing a
common random order on the positive children. At an abort, the real
event can still be evaluated by the full permutation. Its ideal
continuation is integrated out. -/
inductive QueryTree (d : ℕ) where
  | answer (b : Bool)
  | cap (real : Region d) (ideal : ℝ)
  | split (test : Region d) (prob : ℝ) (yes no : QueryTree d)
  | bad (test real : Region d) (prob ideal : ℝ) (no : QueryTree d)

variable {d : ℕ}

def chooseEvent (A B C : Region d) : Region d :=
  fun ω => (A ω ∧ B ω) ∨ (¬ A ω ∧ C ω)

def QueryTree.real : QueryTree d → Region d
  | .answer b => fun _ => b = true
  | .cap A _ => A
  | .split A _ yes no => chooseEvent A yes.real no.real
  | .bad A B _ _ no => chooseEvent A B no.real

def QueryTree.ideal : QueryTree d → ℝ
  | .answer b => if b then 1 else 0
  | .cap _ y => y
  | .split _ p yes no => blend p yes.ideal no.ideal
  | .bad _ _ p y no => blend p y no.ideal

def QueryTree.overflow : QueryTree d → ℝ
  | .answer _ => 0
  | .cap _ _ => 1
  | .split _ p yes no => blend p yes.overflow no.overflow
  | .bad _ _ p _ no => (1-p)*no.overflow

/-- A transcript annotates each branch by the probability of its test in
the true law on that branch. The allowance decreases along the path. -/
inductive Budget (S : Sampling d) : Region d → QueryTree d → ℝ → Prop where
  | answer T b r (hr : 0 ≤ r) : Budget S T (.answer b) r
  | cap T A y r (hr : 0 ≤ r) (hy : 0 ≤ y) (hy' : y ≤ 1) : Budget S T (.cap A y) r
  | split {T A yes no r p} (a cost : ℝ)
      (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
      (law : loss S A T = mass S T * a) (pay : |a-p| ≤ cost)
      (left : Budget S (fun ω => T ω ∧ A ω) yes (r-cost))
      (right : Budget S (fun ω => T ω ∧ ¬A ω) no (r-cost)) :
      Budget S T (.split A p yes no) r
  | bad {T A B no r p y} (a cost : ℝ)
      (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
      (hy : 0 ≤ y) (hy' : y ≤ 1)
      (law : loss S A T = mass S T * a) (pay : a+p ≤ cost)
      (right : Budget S (fun ω => T ω ∧ ¬A ω) no (r-cost)) :
      Budget S T (.bad A B p y no) r

theorem event_split (S : Sampling d) (A B C T : Region d) :
    loss S (chooseEvent A B C) T =
      loss S B (fun ω => T ω ∧ A ω) + loss S C (fun ω => T ω ∧ ¬A ω) := by
  unfold loss mass
  rw [← map_add]
  congr 1
  funext ω
  by_cases h : A ω <;> simp [chooseEvent,h] <;> split_ifs <;> grind

private theorem compose_event {S : Sampling d} {A B C T : Region d} {a x y : ℝ}
    (law : loss S A T = mass S T * a)
    (pos : loss S B (fun ω => T ω ∧ A ω) = mass S (fun ω => T ω ∧ A ω) * x)
    (neg : loss S C (fun ω => T ω ∧ ¬A ω) = mass S (fun ω => T ω ∧ ¬A ω) * y) :
    loss S (chooseEvent A B C) T = mass S T * blend a x y := by
  have h := mass_split S T A
  unfold loss at law
  have eq : mass S (fun ω => T ω ∧ ¬A ω) = mass S T * (1-a) := by linarith
  rw [event_split,pos,neg,law,eq,blend]
  ring

theorem conditional_event (S : Sampling d) (T A : Region d) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ loss S A T = mass S T * x := by
  have h := mass_split S T A
  have l := mass_nonneg S (fun ω => T ω ∧ A ω)
  have u := mass_nonneg S (fun ω => T ω ∧ ¬A ω)
  unfold loss
  by_cases e : mass S T = 0
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  · have p := lt_of_le_of_ne (mass_nonneg S T) (Ne.symm e)
    exact ⟨_,div_nonneg l p.le,(div_le_one p).mpr (by linarith),by field_simp⟩

theorem budget_comparison {S : Sampling d} {T : Region d} {t : QueryTree d} {r : ℝ}
    (h : Budget S T t r) :
    ∃ x, loss S t.real T = mass S T * x ∧ Comparison x t.ideal r t.overflow := by
  induction h with
  | answer T b r hr =>
    cases b
    · refine ⟨0,?_,.weaken hr (.exactLeaf le_rfl zero_le_one)⟩
      simp [QueryTree.real,loss,mass]
      exact map_zero S.E
    · refine ⟨1,?_,.weaken hr (.exactLeaf zero_le_one le_rfl)⟩
      simp [QueryTree.real,loss]
  | cap T A y r hr hy hy' =>
    obtain ⟨x,hx,hx',e⟩ := conditional_event S T A
    exact ⟨x,e,.weaken hr (.overrun hx hx' hy hy')⟩
  | split a cost ha ha' hp hp' law pay _ _ il ir =>
    obtain ⟨x,hx,cx⟩ := il
    obtain ⟨y,hy,cy⟩ := ir
    exact ⟨_,compose_event law hx hy,.weaken (by linarith)
      (.query _ _ ha ha' hp hp' cx cy)⟩
  | @bad T A B no r p y a cost ha ha' hp hp' hy hy' law pay _ ir =>
    obtain ⟨x,hx,hx',ex⟩ := conditional_event S (fun ω => T ω ∧ A ω) B
    obtain ⟨v,hv,cv⟩ := ir
    exact ⟨_,compose_event law ex hv,.weaken (by linarith)
      (.discard a p x y ha ha' hp hp' hx hx' hy hy' cv)⟩

end Response.Cube

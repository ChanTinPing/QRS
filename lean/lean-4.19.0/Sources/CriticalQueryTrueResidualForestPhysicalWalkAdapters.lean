module

public import CriticalQueryTrueResidualForestInducedDecoratedCount
public import CriticalQueryTrueResidualForestHostStationary
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem forest_actual_degree (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    forestHostDegree (univ:Finset V) (forestAdjMatrix G) x=
      ((univ.filter (G.Adj x)).card:ℝ) := by
  unfold forestHostDegree
  calc
    _ = ∑ y ∈ (univ:Finset V).filter (G.Adj x),(1:ℝ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro y _
      unfold forestAdjMatrix
      by_cases h : G.Adj x y
      · rw [ite_eq_left h,ite_eq_left h]
      · rw [ite_eq_right h,ite_eq_right h]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]

omit [DecidableEq V] in
theorem forest_actual_walk_row_and_codegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (lo : ℝ) (hlo : 0<lo) (hD : ∀ x,lo≤((univ.filter (G.Adj x)).card:ℝ))
    (B : ℕ) (hB : ∀ x y,x≠y → (univ.filter (fun z=>G.Adj x z ∧ G.Adj y z)).card≤B) :
    let A := forestAdjMatrix G
    let P := forestHostTransition (univ:Finset V) A
    (∀ x y,0≤P x y ∧ P x y≤1/lo) ∧
    (∀ x,∑ y,P x y=1) ∧
    (∀ x y,x≠y → (∑ z,if G.Adj y z then P x z else 0)≤(B:ℝ)/lo) := by
  classical
  dsimp only
  let A := forestAdjMatrix G
  let P := forestHostTransition (univ:Finset V) A
  let d := forestHostDegree (univ:Finset V) A
  have hd (x : V) : lo≤d x := by unfold d A; rw [forest_actual_degree]; exact hD x
  have hPos (x : V) : 0<d x := hlo.trans_le (hd x)
  have hA (x y : V) : 0≤A x y ∧ A x y≤1 := by
    unfold A forestAdjMatrix; split <;> norm_num
  refine ⟨?_,?_,?_⟩
  · intro x y
    change 0≤A x y/d x ∧ A x y/d x≤1/lo
    exact ⟨div_nonneg (hA _ _).1 (hPos _).le,div_le_div₀ (by norm_num) (hA _ _).2 hlo (hd _)⟩
  · exact fun x=>forest_host_transition_sum univ A x (hPos x).ne'
  · intro x y hne
    let M := (univ:Finset V).filter (fun z=>G.Adj x z ∧ G.Adj y z)
    have he : (∑ z : V,if G.Adj y z then P x z else 0)=(M.card:ℝ)/d x := by
      change (∑ z : V,if G.Adj y z then A x z/d x else 0)=(M.card:ℝ)/d x
      unfold M
      rw [card_filter]
      push_cast
      rw [sum_div]
      apply sum_congr rfl
      intro z _
      by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;> simp [hx,hy,A,forestAdjMatrix]
    change (∑ z : V,if G.Adj y z then P x z else 0)≤(B:ℝ)/lo
    rw [he]
    exact div_le_div₀ (Nat.cast_nonneg B) (by exact_mod_cast hB x y hne) hlo (hd x)

omit [DecidableEq V] in
theorem forest_actual_walk_stationary (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (lo hi : ℝ) (hlo : 0<lo)
    (hD : ∀ x,lo≤((univ.filter (G.Adj x)).card:ℝ) ∧ ((univ.filter (G.Adj x)).card:ℝ)≤hi) :
    let A := forestAdjMatrix G
    let P := forestHostTransition (univ:Finset V) A
    let d := forestHostDegree (univ:Finset V) A
    let w := forestHostStationary (univ:Finset V) A
    (∀ y,∑ x,w x*P x y=w y) ∧ (∀ x,0<w x) ∧ (∑ x,w x=1) ∧
      (∀ x y,w x/w y≤hi/lo) ∧ (∀ x,lo≤d x ∧ d x≤hi) ∧
      (∀ x y,A x y=d x*P x y) := by
  classical
  dsimp only
  let A := forestAdjMatrix G
  let P := forestHostTransition (univ:Finset V) A
  let d := forestHostDegree (univ:Finset V) A
  let w := forestHostStationary (univ:Finset V) A
  let Z := ∑ x,d x
  change (∀ y,∑ x,w x*P x y=w y) ∧ (∀ x,0<w x) ∧ (∑ x,w x=1) ∧
      (∀ x y,w x/w y≤hi/lo) ∧ (∀ x,lo≤d x ∧ d x≤hi) ∧
      (∀ x y,A x y=d x*P x y)
  have hd (x : V) : lo≤d x ∧ d x≤hi := by unfold d A; rw [forest_actual_degree]; exact hD x
  have hPos (x : V) : 0<d x := hlo.trans_le (hd x).1
  have hZ : 0<Z := by
    obtain ⟨x⟩ := ‹Nonempty V›
    exact (hPos x).trans_le (single_le_sum (fun x _=>(hPos x).le) (mem_univ x))
  have hSym (x y : V) : A x y=A y x := by
    unfold A forestAdjMatrix
    by_cases h : G.Adj x y
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · have h' : ¬G.Adj y x := fun h'=>h h'.symm
      rw [ite_eq_right h,ite_eq_right h']
  refine ⟨fun y=>forest_host_stationary_exact univ A (fun x _ y _=>hSym x y)
    (fun x _=>(hPos x).ne') y (mem_univ y),fun x=>div_pos (hPos x) hZ,
    forest_host_stationary_sum univ A hZ.ne',?_,hd,?_⟩
  · intro x y
    change (d x/Z)/(d y/Z)≤hi/lo
    rw [div_div_div_cancel_right₀ hZ.ne']
    exact div_le_div₀ ((hPos x).le.trans (hd x).2) (hd x).2 hlo (hd y).1
  · intro x y
    change A x y=d x*(A x y/d x)
    field_simp [(hPos x).ne']

end
end JSP960.CriticalQuery.FixedSample


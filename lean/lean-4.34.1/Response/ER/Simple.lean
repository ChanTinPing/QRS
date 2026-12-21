module

public import Response.ER.Slots
public import Response.ER.Split
public import Response.ER.Coins
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER
variable {n k : ℕ}

def legal (k : ℕ) (s : Edges n) : Solutions (Fin n) k :=
  univ.filter (fun σ => ∀ e ∈ s, σ e.1 ≠ σ e.2)

theorem mem_legal (s : Edges n) (σ : Fin n → Fin k) :
    σ ∈ legal k s ↔ ∀ e ∈ s, σ e.1 ≠ σ e.2 := by simp [legal]

theorem legal_insert (k : ℕ) (s : Edges n) (e : Fin n × Fin n) :
    legal k (insert e s) = addEdge (legal k s) e.1 e.2 := by
  ext σ
  simp [mem_legal,addEdge,and_comm]

theorem legal_value (k m : ℕ) (s : Edges n) :
    payoff (Fin n) k m (initial (legal k s)) = good k s := by
  classical
  have he : (legal k s).Nonempty ↔ proper k s := by simp [Finset.Nonempty,mem_legal,proper]
  change (survives (legal k s))^(alpha m) = _
  simp only [survives,good,he]
  split <;> simp [Real.zero_rpow (alpha_pos m).ne']

theorem advance_edge {V : Type} (s : Solutions V k) (i j : V) :
    advance (edgeTrial k i j) (initial s) = initial (addEdge s i j) := by
  classical
  have h (a : Unit) : restrictBy (edgeTrial k i j) a s = addEdge s i j := by
    ext σ; rw [restrictBy,mem_filter]; simp [edgeTrial,addEdge]
  apply Ensemble.ext
  funext f
  simp only [advance,initial,Fintype.sum_unique,h]
  simp only [edgeTrial,one_mul]

theorem edge_repeat {V : Type} (s : Solutions V k) (i j : V) :
    addEdge (addEdge s i j) i j = addEdge s i j := by
  ext σ; simp [addEdge]

theorem edge_pow {V : Type} (s : Solutions V k) (i j : V) (f : Obs V k) (m : ℕ) :
    ((act (edgeTrial k i j))^(m+1)) f (initial s) = f (initial (addEdge s i j)) := by
  induction m generalizing s with
  | zero => rw [zero_add,pow_one,act_apply,advance_edge]
  | succ m ih => rw [pow_succ',mul_apply_eq_comp,act_apply,advance_edge,ih,edge_repeat]

theorem edge_coin {V : Type} (s : Solutions V k) (i j : V) (f : Obs V k)
    {t : ℝ} (ht : 0 ≤ t) :
    flow t (act (edgeTrial k i j)) f (initial s) =
      exp (-t)*f (initial s) + (1-exp (-t))*f (initial (addEdge s i j)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (flow_apply t (act (edgeTrial k i j)) f (initial s))
  have hm := ((hasSum_nat_add_iff' 1).mpr (mass_total ht)).mul_right (f (initial (addEdge s i j)))
  simp only [sum_range_one,edge_pow,pow_zero] at h
  have he := h.unique hm
  simp [poissonMass] at he
  linarith

def site (k : ℕ) (e : Fin n × Fin n) := act (edgeTrial k e.1 e.2)

theorem simple_coins (s : Edges n) (k m : ℕ) {t : ℝ} (ht : 0 ≤ t) (a : Edges n) :
    together s (fun _ => t) (site k) (payoff (Fin n) k m) (initial (legal k a)) =
      coin s (1-exp (-t)) (fun b => good k (a ∪ b)) := by
  induction s using Finset.induction_on generalizing a with
  | empty => simp [together_empty,coin_empty,legal_value]
  | @insert e s he ih =>
    rw [together_insert he _ _ (by intro j _;exact act_comm _ _),mul_apply_eq_comp,coin_insert he]
    unfold site at ih ⊢
    rw [edge_coin _ _ _ _ ht,← legal_insert k a e]
    rw [ih a,ih (insert e a),sub_sub_cancel]
    simp [Finset.insert_union,Finset.union_insert]
end Response.ER

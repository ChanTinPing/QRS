module

public import CriticalQueryHostBranchSurvival
@[expose] public section

/-!
# Finite private host branching forest: exact law and survival event
There is a distinct coordinate per occurrence and per child label. Labels
may repeat as vertices of G but never as coordinates in the tree.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]

omit [Fintype V] in
theorem probability_compl_sum {A : Type*} [Fintype A] (p : FiniteLaw A) (e : A→Prop) :
    probability p e+probability p (fun x => ¬e x)=1 := by
  unfold probability
  rw [← sum_add_distrib,← p.total]
  exact sum_congr rfl fun x _ => by by_cases h : e x <;> simp [h]

theorem pi_probability_all (P : I→FiniteLaw V) (f : I→V→Prop) :
    probability (piLaw P) (fun w => ∀ i, f i (w i)) =
      ∏ i, probability (P i) (f i) := by
  classical
  let g := fun i z => if f i z then (P i).mass z else 0
  have he (w : I→V) :
      (if ∀ i, f i (w i) then (piLaw P).mass w else 0) = ∏ i, g i (w i) := by
    by_cases hw : ∀ i, f i (w i)
    · rw [ite_eq_left hw]
      exact prod_congr rfl fun i _ => by simp [g,hw i]
    · rw [ite_eq_right hw]
      push Not at hw
      obtain ⟨i,hi⟩ := hw
      exact (prod_eq_zero (mem_univ i) (by simp [g,hi])).symm
  have h := (prod_univ_sum (fun _ : I => (univ : Finset V)) g).symm
  rw [Fintype.piFinset_univ] at h
  unfold probability
  calc
    _ = ∑ w : I→V, ∏ i, g i (w i) := sum_congr rfl fun w _ => by
      by_cases hw : ∀ i, f i (w i) <;> simpa only [hw,ite_true,ite_false] using he w
    _ = _ := by rw [h]
end
end JSP960.CriticalQuery.Predictable

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

universe u
def PrivateBranchTape (V : Type u) : ℕ→Type u
  | 0 => PUnit
  | n+1 => V→Bool×PrivateBranchTape V n

variable {V : Type*} [Fintype V] [DecidableEq V]

instance privateBranchTapeFintype : (n : ℕ)→Fintype (PrivateBranchTape V n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 => by
    letI : Fintype (PrivateBranchTape V n) := privateBranchTapeFintype n
    exact inferInstanceAs (Fintype (V→Bool×PrivateBranchTape V n))

def privateBranchLaw (p : ℝ) (h0 : 0≤p) (h1 : p≤1) :
    (n : ℕ)→FiniteLaw (PrivateBranchTape V n)
  | 0 => nilLaw
  | n+1 => piLaw (fun _ : V => join (bern p h0 h1) (fun _ => privateBranchLaw p h0 h1 n))

omit [Fintype V] [DecidableEq V] in
def privateAlive (G : SimpleGraph V) : (n : ℕ)→V→PrivateBranchTape V n→Prop
  | 0,_,_ => True
  | n+1,x,w => ∃ z, G.Adj x z ∧ (w z).1=true ∧ privateAlive G n z (w z).2

omit [Fintype V] [DecidableEq V] in
def realizedHostPath (G : SimpleGraph V) :
    (n : ℕ)→V→PrivateBranchTape V n→Path V n→Prop
  | 0,_,_,_ => True
  | n+1,x,w,u => G.Adj x u.1 ∧ (w u.1).1=true ∧ realizedHostPath G n u.1 (w u.1).2 u.2

omit [Fintype V] [DecidableEq V] in
theorem privateAlive_iff_path (G : SimpleGraph V) (n : ℕ) (x : V) (w : PrivateBranchTape V n) :
    privateAlive G n x w ↔ ∃ u : Path V n, realizedHostPath G n x w u := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => ⟨PUnit.unit,trivial⟩,fun _ => trivial⟩
  | succ n ih =>
    constructor
    · rintro ⟨z,hxz,hz,ha⟩
      obtain ⟨u,hu⟩ := (ih z (w z).2).mp ha
      exact ⟨(z,u),hxz,hz,hu⟩
    · rintro ⟨⟨z,u⟩,hxz,hz,hu⟩
      exact ⟨z,hxz,hz,(ih z (w z).2).mpr ⟨u,hu⟩⟩

theorem privateAlive_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (h0 : 0≤p) (h1 : p≤1) (n : ℕ) (x : V) :
    probability (privateBranchLaw p h0 h1 n) (privateAlive G n x) =
      branchSurvival G p n x := by
  classical
  induction n generalizing x with
  | zero =>
    change probability (privateBranchLaw p h0 h1 0) (fun _ => True) = 1
    norm_num [probability_const]
  | succ n ih =>
    let Q : FiniteLaw (PrivateBranchTape V n) := privateBranchLaw p h0 h1 n
    let J := join (bern p h0 h1) (fun _ => Q)
    let e := fun z : V => fun u : Bool×PrivateBranchTape V n =>
      G.Adj x z ∧ u.1=true ∧ privateAlive G n z u.2
    let L : FiniteLaw (PrivateBranchTape V (n+1)) := privateBranchLaw p h0 h1 (n+1)
    have hno : (fun w : PrivateBranchTape V (n+1) => ¬privateAlive G (n+1) x w) =
        (fun w => ∀ z, ¬e z (w z)) := by
      funext w
      exact propext not_exists
    have hno' : probability L (fun w => ¬privateAlive G (n+1) x w) =
        ∏ z, probability J (fun u => ¬e z u) := by
      rw [hno]
      exact pi_probability_all (fun _ : V => J) (fun z u => ¬e z u)
    have hYes (z : V) : probability J (e z) = if G.Adj x z then p*branchSurvival G p n z else 0 := by
      unfold J
      rw [probability_join,Fintype.sum_bool]
      by_cases hz : G.Adj x z
      · have hf : (fun a : PrivateBranchTape V n => e z (false,a)) = fun _ => False := by
          funext w; simp [e]
        have ht : (fun a : PrivateBranchTape V n => e z (true,a)) = privateAlive G n z := by
          funext w; simp [e,hz]
        rw [hf,ht,probability_const]
        simp [Q,ih,hz,bern]
      · have hh (b : Bool) : (fun a : PrivateBranchTape V n => e z (b,a)) = fun _ => False := by
          funext w; simp [e,hz]
        simp only [hh,probability_const,ite_false,mul_zero,add_zero,ite_eq_right hz]
    have hNo (z : V) : probability J (fun u => ¬e z u) =
        if G.Adj x z then 1-p*branchSurvival G p n z else 1 := by
      have HH := probability_compl_sum J (e z)
      rw [hYes] at HH
      by_cases hz : G.Adj x z <;> simp only [hz,ite_true,ite_false] at HH ⊢ <;> linarith
    simp_rw [hNo] at hno'
    have hey := probability_compl_sum L (privateAlive G (n+1) x)
    rw [hno'] at hey
    change probability L _ = _
    unfold branchSurvival aliveParent neighbors hostHits
    rw [prod_filter]
    linarith

#print axioms privateAlive_iff_path
#print axioms privateAlive_exact
end
end JSP960.CriticalQuery.FixedSample

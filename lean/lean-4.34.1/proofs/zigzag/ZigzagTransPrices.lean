module

public import ZigzagTransColumns
@[expose] public section

/-! An untouched hole costs the exact two-slot numerator. Once
one endpoint is fixed, it can use at most one class, its cost being
bounded by the one-slot numerator of that class. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {e : Pair n}

def edgeCharge (S : Block n) (τ : Equiv.Perm V) (P : Finset (Block n)) (e : Pair n) (m : ℕ) :=
  ∑ D : P, if allow τ D.val (ends e ∩ S)
    then slotWeight D.val (freeEnds V S (some e)) m else 0

theorem endpoints (hv : e ∈ inside V) (S : Block n) :
    freeEnds V S (some e) = ends e \ S :=
  inter_eq_left.mpr (sdiff_subset.trans (end_sub hv))

theorem untouched (hp : P ∈ parts V b k) (τ : Equiv.Perm V)
    (hv : e ∈ inside V) (hs : Disjoint (ends e) S) (m : ℕ) :
    edgeCharge S τ P e m = 2*(internal P).card/(m:ℝ)^2 := by
  have h1 (D : Block n) : allow τ D (ends e ∩ S) := by
    rw [disjoint_iff_inter_eq_empty.mp hs]
    exact fun _ h => (notMem_empty _ h).elim
  have h2 : (freeEnds V S (some e)).card = 2 := by
    rw [endpoints hv,sdiff_eq_self_of_disjoint hs,end_size (inside_subset _ hv)]
  simp only [edgeCharge,ite_eq_left (h1 _),slotWeight,h2,Nat.descFactorial_eq_factorial_mul_choose,
    show Nat.factorial 2 = 2 from rfl,Nat.cast_mul,Nat.cast_ofNat,← sum_div,← mul_sum]
  rw [internal_card hp,Nat.cast_sum]
  exact congrArg (fun x : ℝ => 2*x/(m:ℝ)^2)
    (sum_attach P (fun D => (D.card.choose 2:ℝ)))

theorem touched (hp : P ∈ parts V b k) (τ : Equiv.Perm V)
    (hv : e ∈ inside V) (hs : ¬Disjoint (ends e) S) (hn : e ∉ inside S) (m : ℕ) :
    edgeCharge S τ P e m ≤ (b:ℝ)/m := by
  have he := inside_subset V hv
  obtain ⟨x,hx⟩ := not_disjoint_iff_nonempty_inter.mp hs
  have ns : ¬ends e ⊆ S := fun h => hn (Cover.mono_inside h (end_inside he))
  have h2 : (freeEnds V S (some e)).card = 1 := by
    rw [endpoints hv]
    have z := card_sdiff_add_card_inter (ends e) S
    rw [end_size he] at z
    have p := card_pos.mpr (show (ends e ∩ S).Nonempty from ⟨x,hx⟩)
    have q : 0 < (ends e \ S).card := card_pos.mpr (sdiff_nonempty.mpr ns)
    omega
  let A := (univ : Finset P).filter (fun D => allow τ D.val (ends e ∩ S))
  have count : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra h
    exact disjoint_left.mp (separate_columns hp h)
      ((mem_filter.mp hi).2 _ hx) ((mem_filter.mp hj).2 _ hx)
  rw [edgeCharge,← sum_filter]
  refine le_trans (sum_le_sum (g := fun _ => (b:ℝ)/m) ?_) ?_
  · intro D _
    have h := (mem_Ico.mp (mem_filter.mp
      (mem_powerset.mp (mem_filter.mp hp).1 D.property)).2).2
    rw [slotWeight,h2,Nat.descFactorial_one,pow_one]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h.le) (by positivity)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast count)

theorem total_columns (S : Block n) (τ : Equiv.Perm V) (P : Finset (Block n))
    (H : ER.Edges n) (m : ℕ) :
    ∑ D : P, colCharge S τ H D.val m = ∑ e ∈ H, edgeCharge S τ P e m := by
  simp only [colCharge,available,sum_filter,edgeCharge]
  exact sum_comm
#print axioms touched

end Response.Zigzag.Replica.FibreRepair.Transition
end

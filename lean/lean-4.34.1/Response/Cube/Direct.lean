module

public import Response.Cube.Prefixes
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal.Clock
open Spine

variable {d n m k : ℕ} {K W : Finset (Edge d)} {x : K → ℝ} {t : ℝ}

def positives (b : RowData d n m) (t : ℝ) :=
  Finset.univ.filter fun i => b.slots i ∈ triple d n t

def localBill (B : W → RowData d n m) (t : ℝ) :=
  ∑ e : W, (1 + 3 * ((positives (B e) t).card:ℝ))

theorem positives_le (hm : 0 < m) (upper : m+1 ≤ d)
    (b : RowData d n (m+1)) (t : ℝ) :
    (positives b t).card ≤ (tags (Route.start d n m hm) b t).card := by
  apply Finset.card_le_card_of_injOn (fun i => Fin.castLE upper i)
  · intro i hi
    change Fin.castLE upper i ∈ tags (Route.start d n m hm) b t
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change b.slots (Route.idx (by omega) (Fin.castLE upper i)) ∈ triple d n t
    rw [idx_cast]
    exact (Finset.mem_filter.mp hi).2
  · intro i _ j _ eq
    exact Fin.ext (congrArg (fun z : Fin d => z.val) eq)

theorem local_le (hd : 4 ≤ d) (hm : d-2 ≤ m+1) (upper : m+1 ≤ d)
    (B : W → RowData d n (m+1)) (t : ℝ)
    (pos : ∀ f : W, 0 < value x f.val)
    (regular : ∀ f, goodRows d n (m+1) (B f).slots) :
    localBill B t ≤ layer hd hm x B t 0 := by
  have hp : 0 < m := by omega
  rw [layer,dite_eq_left (Nat.zero_le _)]
  apply Finset.sum_le_sum
  intro e _
  let i : Code d 0 := Fin.elim0
  refine le_trans ?_ (Finset.single_le_sum (f:=fun c : Code d 0 =>
    fee x B t e (Route.build hd hm (Nat.zero_le n) c))
      (fun _ _ => fee_nn _ _ _ _ _) (Finset.mem_univ i))
  rw [Route.build,fee,ite_eq_left (root_reach hp e pos regular)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (positives_le hp upper _ _)) (by norm_num))

theorem child_bill (hd : 4 ≤ d) (hm : d-2 ≤ m+1) (upper : m+1 ≤ d)
    {B : W → RowData d (n+1) (m+1)} {ρ : Ranking K} {ω : Outcome d}
    {U : Finset (EventSlot d)} {L : ∀ q : U, kids q.val → RowData d n (d-2)}
    (g : ∀ q : U, Descent B x q.val (L q)) (ord : x ∈ bin t ρ) (known : W ⊆ K)
    (ready : ∀ e : W, (B e).ready ρ x e.val t)
    (seen : ∀ q : U, Entered ρ x B t ω q.val)
    (pos : ∀ f : W, 0 < value x f.val)
    (regular : ∀ f, goodRows d (n+1) (m+1) (B f).slots) :
    (∑ q : U, fuel hd le_rfl x (L q) t) + localBill B t ≤ fuel hd hm x B t :=
  (add_le_add le_rfl (local_le hd hm upper B t pos regular)).trans
    (fuel_step hd hm upper g ord known ready seen)

end Response.Cube.Ideal.Clock

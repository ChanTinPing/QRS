module

public import Response.Cube.Prefixes
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal.Clock
open Spine Route Forest

variable {d n m k : ℕ} {K W : Finset (Edge d)} {x : K → ℝ} {t : ℝ} {X : Space}
    {B : W → RowData d n (d-1)}

theorem charge_nn (F : Charges X d t) (k : ℕ) (i : Code d k) (z : X.Ω) :
    0 ≤ chargeAt F k i z := by
  exact mul_nonneg (by norm_num) (add_nonneg (bit_nn _ _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => bit_nn _ _))

theorem fee_le (hd : 4 ≤ d) (lo : 0 ≤ t) (hi : t ≤ 1)
    {π : X.Ω → (Route.rows d n).Ω} (hπ : Draw X (Route.rows d n) π)
    (z : X.Ω) (e : W) (slot : (B e).slots = π z) (live : value x e.val ≤ t)
    (h : k ≤ n) (i : Code d k) :
    fee x B t e (Route.build hd (by omega) h i) ≤
      chargeAt (Route.charges hd (by omega) lo hi hπ) k i z := by
  let r := Route.build hd (show d-2 ≤ d-1 by omega) h i
  unfold fee
  split
  · rename_i vis
    have v : π z ∈ r.p.visits t := by
      rw [← slot]
      exact ⟨vis.visit.1,vis.visit.2.trans live⟩
    apply label_cost
    · simp only [Route.charges,dite_eq_left h,mem_preimage]
      exact v
    · intro b hb
      simp only [Route.charges,dite_eq_left h,mem_preimage]
      exact ⟨v,slot ▸ (Finset.mem_filter.mp hb).2⟩
  · exact charge_nn _ _ _ _

def which (d n : ℕ) (b : Bool) : (desc d n).Ω → (Route.rows d n).Ω :=
  if b then Prod.snd else Prod.fst

theorem coordinate (d n : ℕ) (b : Bool) : Draw (desc d n) (Route.rows d n) (which d n b) := by
  cases b
  · exact measurePreserving_fst
  · exact measurePreserving_snd

theorem root_count (hd : 4 ≤ d) (ht : 0 < t) (hi : t ≤ 1)
    (z : (desc d n).Ω) (id : W → Bool) (inj : Function.Injective id)
    (slot : ∀ e, (B e).slots = which d n (id e) z) (live : ∀ e : W, value x e.val ≤ t) :
    fuel hd (by omega) x B t ≤ counts hd ht hi z := by
  let a := fun b : Bool => Route.charges hd (show d-2 ≤ d-1 by omega) ht.le hi (coordinate d n b)
  let c := fun b : Bool => load (a b) (n+1) z
  have eq : counts hd ht hi z = ∑ b : Bool, c b := by
    rw [Fintype.sum_bool,add_comm]
    rfl
  rw [eq]
  let v := fun k b => ∑ i, chargeAt (a b) k i z
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), ∑ b, v k b := by
      apply Finset.sum_le_sum
      intro k hk
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [layer,dite_eq_left h]
      exact sum_inject id inj _ _ (fun _ => Finset.sum_nonneg fun _ _ => charge_nn _ _ _ _)
        (fun e => Finset.sum_le_sum fun i _ =>
          fee_le hd ht.le hi (coordinate d n (id e)) z e (slot e) (live e) h i)
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro b _
      exact le_add_of_nonneg_left zero_le_one

end Response.Cube.Ideal.Clock

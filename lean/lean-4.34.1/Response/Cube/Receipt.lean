module

public import Response.Cube.Direct
public import Response.Cube.Counter
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal.Clock

variable {d n m k : ℕ} {K W : Finset (Edge d)} {x : K → ℝ} {t : ℝ}

/-- A completed merge can have several child receipts, one for each
distinct event actually entered. At a partial row the local charge is
an upper bound even if some slots remain unread. -/
inductive Receipt (x : K → ℝ) (t : ℝ) :
    {n m : ℕ} → {W : Finset (Edge d)} → (W → RowData d n m) → ℝ → Prop
  | stop {n m : ℕ} {W : Finset (Edge d)} {B : W → RowData d n m} {r : ℝ}
      (le : r ≤ localBill B t) : Receipt x t B r
  | merge {n m : ℕ} {W : Finset (Edge d)} {B : W → RowData d (n+1) (m+1)}
      {ρ : Ranking K} {ω : Outcome d} {r : ℝ}
      {U : Finset (EventSlot d)} {L : ∀ q : U, kids q.val → RowData d n (d-2)}
      (g : ∀ q : U, Descent B x q.val (L q)) (ord : x ∈ bin t ρ) (known : W ⊆ K)
      (ready : ∀ e : W, (B e).ready ρ x e.val t)
      (seen : ∀ q : U, Entered ρ x B t ω q.val)
      (cost : U → ℝ) (child : ∀ q : U, Receipt x t (L q) (cost q))
      (le : r ≤ (∑ q, cost q) + localBill B t) : Receipt x t B r

theorem direct_bound (hd : 4 ≤ d) (hm : d-2 ≤ m) (upper : m ≤ d)
    {B : W → RowData d n m}
    (pos : ∀ f : W, 0 < value x f.val)
    (regular : ∀ f, goodRows d n m (B f).slots) :
    localBill B t ≤ fuel hd hm x B t := by
  cases m with
  | zero => omega
  | succ m =>
    unfold fuel
    exact (local_le hd hm upper B t pos regular).trans
      (Finset.single_le_sum (f:=layer hd hm x B t)
        (fun _ _ => layer_nn _ _ _ _ _ _) (Finset.mem_range.mpr (Nat.succ_pos n)))

theorem Receipt.bound (hd : 4 ≤ d) (hm : d-2 ≤ m) (upper : m ≤ d)
    {B : W → RowData d n m} {r : ℝ} (h : Receipt x t B r)
    (pos : ∀ f : W, 0 < value x f.val)
    (regular : ∀ f, goodRows d n m (B f).slots) :
    r ≤ fuel hd hm x B t := by
  induction h with
  | stop le => exact le.trans (direct_bound hd hm upper pos regular)
  | @merge n m W B ρ ω r U L g ord known ready seen cost child le ih =>
    refine le.trans (le_trans (add_le_add ?_ le_rfl)
      (child_bill hd hm upper g ord known ready seen pos regular))
    apply Finset.sum_le_sum
    intro q _
    let o : W := ⟨q.val.1,(g q).owner⟩
    have clean (e : kids q.val) := regular o (g q).idx ((g q).label e)
    apply ih q le_rfl (by omega)
    · intro f
      rw [(g q).clock]
      exact (clean f).1
    · intro f
      rw [(g q).rows]
      exact (clean f).2

end Response.Cube.Ideal.Clock

module

public import ERFreshRead
@[expose] public section

/-! A bound on the total reserve and lower bounds on the old counts
suffice for all fresh letters, including self-reversing ones. -/
noncomputable section
namespace Response.ERLower.SingleStage
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open scoped Classical

variable {A Z Y S : Type} [Fintype A] [Fintype Z] [Fintype S]
    {rev : A → A} {m h H : ℕ} (B : SingleStage rev Z Y S m h H)

def Enough (r₀ : ℝ) :=
  ∀ z : B.Prefix, ∀ s, (H:ℝ)+h ≤ ((Pairing.blank rev (B.words z.val.1)).stock s:ℝ)*r₀

theorem fresh_fit {r₀ : ℝ} (pos : 0 ≤ r₀) (fit : B.Enough r₀) (w : B.Hidden)
    (v : Fin h → A) (a : Attachment (B.state w) v) (j : Fin h) :
    (freshStock B.hr w.2 a (v j):ℝ)+Fintype.card (Fin h) ≤
      Fintype.card {x // Sum.elim (B.tags w) v x=v j}*r₀ := by
  let s := v j
  have before : (B.state w).stock s ≤ H := by
    refine le_trans ?_ (B.holes_correct w).le
    exact Fintype.card_le_of_injective
      (fun z : (B.state w).Supply s => (⟨z.val,z.property.2⟩ : {x // (B.state w).Hole x}))
      (fun _ _ h => Subtype.ext (congrArg (fun u : {x // (B.state w).Hole x} => u.val) h))
  have hs : freshStock B.hr w.2 a s ≤ H := by
    refine le_trans ?_ before
    exact (Nat.le_add_left _ _).trans_eq (congrFun (stock_fresh_eq B.hr w.2 a) s)
  have he : (Pairing.blank rev (B.words w.1.val.1)).stock s ≤
      Fintype.card {x // Sum.elim (B.tags w) v x=s} := by
    refine Fintype.card_le_of_injective
      (fun z : (Pairing.blank rev (B.words w.1.val.1)).Supply s =>
        (⟨Sum.inl z.val,z.property.1⟩ : {x // Sum.elim (B.tags w) v x=s})) ?_
    exact fun _ _ h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
  rw [Fintype.card_fin]
  exact (add_le_add (Nat.cast_le.mpr hs) le_rfl).trans
    ((fit w.1 s).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) pos))

theorem open_prefix {r₀ c : ℝ} (pos : 0 ≤ r₀) (fit : B.Enough r₀) (hc : 0 ≤ c)
    (z : B.Prefix) (v : Fin h → A) (f : Graph (S ⊕ Fin h) → ℝ) (short : ShortGraph c f) :
    avg (uniform (B.Injection z)) (fun d => attachedRead B.hr (sewBlank B.hr d) v f) ≤
      orderRead B.hr (Sum.elim (B.words z.val.1) v) (Sum.elim z.val.2 v) f +
        h*r₀*(h*(8*c)) := by
  let w : B.Hidden := ⟨z,B.canonicalPrefix z⟩
  have att : Nonempty (Attachment (B.state w) v) :=
    buffer_attachment _ _ (fun s => by rw [Fintype.card_fin]; exact B.stock_buffer w s)
  let a := Classical.choice att
  simpa only [Fintype.card_fin] using
    open_read B.hr w.2 a hc (B.fresh_fit pos fit w v a) f short

#print axioms open_prefix
end Response.ERLower.SingleStage

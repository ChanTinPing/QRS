module

public import ERStarSampler
public import Response.SATGraph.Bulk
@[expose] public section

/-! The two concentration bands use independent whole macros for supply
and independent oriented requests for demand. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

abbrev Input (l : ℕ) (A : Type) (k n : ℕ) := Fin n → Z l × Tape l A k

variable {d : ℝ} {k n l : ℕ} {A : Type} [Fintype A]
    (hd : 0 < d) (π : Stars l A k) (rev : A → A)

def labels (x : Input l A k n) : Slots (n*B l) → A := stageTag (fun i => (x i).2)

omit [Fintype A] in
theorem labels_sum (s : A) (x : Input l A k n) :
    ((Pairing.blank rev (labels x)).stock s : ℝ) = volume (gives s) x := by
  let e : Fin n × Slots (B l) ≃ Slots (n*B l) :=
    (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl Bool))
  have read (j : Fin n) (y : Slots (B l)) : labels x (e (j,y)) = ((x j).2 y).tag := by
    change (((x (e.symm (e (j,y))).1).2) (e.symm (e (j,y))).2).tag = _
    rw [e.symm_apply_apply]
  unfold Pairing.stock Pairing.Supply
  rw [Fintype.card_subtype,card_filter]
  push_cast
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp [Pairing.Hole,Pairing.blank,read,gives,volume]

private theorem oscillation {X Y : Type} [Fintype Y] (p : X → Y → Prop)
    (x y : X) :
    |(∑ b, if p x b then (1:ℝ) else 0) - (∑ b, if p y b then (1:ℝ) else 0)| ≤
      Fintype.card Y := by
  have b (z : X) : (∑ b, if p z b then (1:ℝ) else 0) ∈ Set.Icc (0:ℝ) (Fintype.card Y) := by
    refine ⟨sum_nonneg fun _ _ => by split <;> norm_num,?_⟩
    exact (sum_le_sum (g:=fun _ => (1:ℝ)) (fun _ _ => by split <;> norm_num)).trans (by simp)
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (b y).1).trans (b x).2,
    (sub_le_self _ (b x).1).trans (b y).2⟩

omit [Fintype A] in
theorem gives_lip (s : A) (x y : Z l × Tape l A k) :
    |gives s x - gives s y| ≤ 2*(B l:ℝ) := by
  refine (oscillation (fun (p : Z l × Tape l A k) b => (p.2 b).tag = s) x y).trans ?_
  simp [Profile.Slots,mul_comm]

omit [Fintype A] in
theorem needs_lip (s : A) (x y : A) : |needs rev s x - needs rev s y| ≤ 2 := by
  refine (oscillation (fun a (b : Bool) => rev (if b then a else rev a) = s) x y).trans ?_
  simp

end Response.ERLower.Macro

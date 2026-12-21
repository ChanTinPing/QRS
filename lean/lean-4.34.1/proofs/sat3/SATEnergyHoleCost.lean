module

public import SATEnergyPinnedPool
@[expose] public section

/-!
# The actual hole cost of a typed socket read

For a fixed revealed history the unseen sources of a given colour remain
exchangeable in the *same physical matching pool*. Charging the total
remaining stock gives a hard bound for a hole at the next source. This
is complementary to uniformity of its partner conditioned on a non-hole.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.SATGraph Equiv

variable {S A : Type} [Fintype S] [Fintype A]
variable {rev : A → A} {col : S → A} {stock : A → ℕ}
variable {pins : Finset S} {record : S → S}

abbrev UnseenColour (col : S → A) (pins : Finset S) (a : A) :=
  {x : S // col x = a ∧ x ∉ pins}

def swapHistory {y z : S} (g : Shuffle col) (_hswap : g.val = Equiv.swap y z)
    (hfix : ∀ i ∈ pins, g.val i = i) (hrecord : ∀ u ∈ pins, record u ∈ pins)
    (P : PinnedPool rev col stock pins record) : PinnedPool rev col stock pins record := by
  let Q := P.val.val
  let R := Q.relabel g
  refine ⟨⟨R,(Q.relabel_stock g).trans P.val.property⟩,?_⟩
  intro i hi
  have h := pairing_mate_relabel Q g i
  rw [hfix i hi,P.property i hi,hfix (record i) (hrecord i hi)] at h
  exact h

omit [Fintype A] in
theorem swapHistory_involutive {y z : S} (g : Shuffle col) (hswap : g.val = Equiv.swap y z)
    (hfix : ∀ i ∈ pins, g.val i = i) (hrecord : ∀ u ∈ pins, record u ∈ pins) :
    Function.Involutive (swapHistory (rev := rev) (stock := stock) g hswap hfix hrecord) := by
  intro P
  apply Subtype.ext
  apply Subtype.ext
  apply Pairing.ext
  intro a b
  change ((P.val.val.relabel g).relabel g).adj a b ↔ P.val.val.adj a b
  simp [Pairing.relabel,hswap,Equiv.swap_apply_self]

omit [Fintype S] [Fintype A] in
theorem relabel_hole (Q : Pairing rev col) (g : Shuffle col) (i : S) :
    (Q.relabel g).Hole (g.val i) ↔ Q.Hole i := by
  constructor
  · intro h j hj
    exact h _ ((Q.relabel_adj g _ _).mpr hj)
  · intro h j hj
    obtain ⟨k,rfl⟩ := g.val.surjective j
    exact h _ ((Q.relabel_adj g _ _).mp hj)

def poolHoleBill (x : S) (P : PinnedPool rev col stock pins record) : ℝ :=
  if P.val.val.Hole x then 1 else 0

theorem uniform_pinned_hole_same [Nonempty (PinnedPool rev col stock pins record)]
    (hrecord : ∀ u ∈ pins, record u ∈ pins) (a : A)
    (x y : UnseenColour col pins a) :
    Probe.avg (Probe.uniform (PinnedPool rev col stock pins record)) (poolHoleBill x.val) =
      Probe.avg (Probe.uniform (PinnedPool rev col stock pins record)) (poolHoleBill y.val) := by
  let g := swapColour (x.property.1.trans y.property.1.symm)
  have hswap : g.val = Equiv.swap x.val y.val := rfl
  have hfix (i : S) (hi : i ∈ pins) : g.val i = i := by
    rw [hswap,Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => x.property.2 (h ▸ hi)
    · exact fun h => y.property.2 (h ▸ hi)
  let e := (swapHistory_involutive (rev := rev) (stock := stock) g hswap hfix hrecord).toPerm
  have he (P : PinnedPool rev col stock pins record) :
      (poolHoleBill x.val (e P)) = poolHoleBill y.val P := by
    have h := relabel_hole P.val.val g y.val
    rw [hswap,Equiv.swap_apply_right] at h
    change (if (P.val.val.relabel g).Hole x.val then 1 else 0 : ℝ) =
      if P.val.val.Hole y.val then 1 else 0
    rw [h]
  unfold Probe.avg
  rw [← Equiv.sum_comp e]
  simp only [Probe.uniform,he]

omit [Fintype A] in
theorem count_unseen_holes_le (a : A) (P : PinnedPool rev col stock pins record) :
    (∑ x : UnseenColour col pins a, poolHoleBill x.val P) ≤ (stock a : ℝ) := by
  let Q := P.val.val
  let embed : {x : UnseenColour col pins a // Q.Hole x.val} → Q.Supply a :=
    fun x => ⟨x.val.val,x.val.property.1,x.property⟩
  have h := Fintype.card_le_of_injective embed (by
    intro x y h
    have he := congrArg (fun v : Q.Supply a => v.val) h
    exact Subtype.ext (Subtype.ext he))
  change Fintype.card {x : UnseenColour col pins a // Q.Hole x.val} ≤ Q.stock a at h
  rw [P.val.property] at h
  change (∑ x : UnseenColour col pins a, if Q.Hole x.val then 1 else 0) ≤ _
  rw [Finset.sum_boole,← Fintype.card_subtype]
  exact_mod_cast h

/-- At a genuine adaptive prefix the hole probability costs at most the
remaining class's supply bound divided by its available source count.
In particular global sublinear holes are harmless for fixed positive
limiting colour mass. -/
theorem uniform_pinned_hole_bound [Nonempty (PinnedPool rev col stock pins record)]
    (hrecord : ∀ u ∈ pins, record u ∈ pins) (a : A)
    (x : UnseenColour col pins a) :
    Probe.avg (Probe.uniform (PinnedPool rev col stock pins record)) (poolHoleBill x.val) ≤
      (stock a : ℝ) / Fintype.card (UnseenColour col pins a) := by
  let μ := Probe.uniform (PinnedPool rev col stock pins record)
  have hn : 0 < (Fintype.card (UnseenColour col pins a) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have h := (Probe.mono μ (g := fun _ => (stock a : ℝ)) (count_unseen_holes_le a)).trans_eq
    (Probe.avg_const _ _)
  rw [Probe.avg_sum] at h
  have he (y : UnseenColour col pins a) :
      Probe.avg μ (poolHoleBill y.val) = Probe.avg μ (poolHoleBill x.val) :=
    uniform_pinned_hole_same hrecord a y x
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact (le_div_iff₀ hn).mpr (by simpa only [mul_comm] using h)

#print axioms uniform_pinned_hole_same
#print axioms count_unseen_holes_le
#print axioms uniform_pinned_hole_bound
end Response.SATModel.EnergyBridge

module

public import Response.SATGraph.Stage
public import SATEnergyColourReveal
@[expose] public section

/-!
# A genuinely selected pairing: uniform partner after exact pin history

The finite state here is the actual `Pairing.Pool` matched by the typed
sampler. A history fixes the mates of all exposed sockets, including both
endpoints of every recorded edge and the self-mate of every recorded hole.
Once the next source is known not to be a hole, permutations of the unseen
opposite-colour sockets fix that history and preserve the stock. Hence its
actual mate is uniform on those sockets, even for a history assembled by
previous adaptive queries. No replacement assumption is made.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.SATGraph Equiv

variable {S A : Type} [Fintype S] [Fintype A]
variable {rev : A → A} {col : S → A}

omit [Fintype S] [Fintype A] in
theorem pairing_mate_relabel (P : Pairing rev col) (g : Shuffle col) (x : S) :
    (P.relabel g).mate (g.val x) = g.val (P.mate x) := by
  by_cases h : P.Hole x
  · have hh : (P.relabel g).Hole (g.val x) := by
      intro y hy
      obtain ⟨z,rfl⟩ := g.val.surjective y
      exact h _ ((P.relabel_adj g _ _).mp hy)
    rw [(P.relabel g).mate_hole hh, P.mate_hole h]
  · exact (P.relabel g).mate_of_adj ((P.relabel_adj g _ _).mpr (P.adj_mate h))

omit [Fintype S] [Fintype A] in
theorem pairing_nonhole_iff (P : Pairing rev col) (x : S) :
    ¬ P.Hole x ↔ P.mate x ≠ x := by
  constructor
  · intro h he
    have hadj := P.adj_mate h
    rw [he] at hadj
    exact P.loopless x hadj
  · exact fun h he => h (P.mate_hole he)

abbrev PinnedPool (rev : A → A) (col : S → A) (stock : A → ℕ)
    (pins : Finset S) (record : S → S) :=
  {P : Pairing.Pool rev col stock // ∀ x ∈ pins, P.val.mate x = record x}

abbrev MatchedAt {rev : A → A} {col : S → A} {stock : A → ℕ}
    {pins : Finset S} {record : S → S} (x : S) :=
  {P : PinnedPool rev col stock pins record // ¬ P.val.val.Hole x}

abbrev UnseenPartner (rev : A → A) (col : S → A) (pins : Finset S) (x : S) :=
  {y : S // col y = rev (col x) ∧ y ∉ pins}

def physicalMate {stock : A → ℕ} {pins : Finset S} {record : S → S} (x : S) (hx : x ∉ pins)
    (hrecord : ∀ u ∈ pins, record u ∈ pins) :
    MatchedAt (rev := rev) (col := col) (stock := stock) (pins := pins) (record := record) x →
      UnseenPartner rev col pins x := by
  intro P
  let Q := P.val.val.val
  refine ⟨Q.mate x,Q.typed (Q.adj_mate P.property),?_⟩
  intro hm
  have he := P.val.property (Q.mate x) hm
  have hp := hrecord (Q.mate x) hm
  rw [← he,Q.mate_mate] at hp
  exact hx hp

def swapColour {col : S → A} {y z : S} (h : col y = col z) : Shuffle col :=
  ⟨Equiv.swap y z, fun x => by
    rcases eq_or_ne x y with rfl | hy
    · simpa only [Equiv.swap_apply_left] using h.symm
    rcases eq_or_ne x z with rfl | hz
    · simpa only [Equiv.swap_apply_right] using h
    · rw [Equiv.swap_apply_of_ne_of_ne hy hz]⟩

def matchedSwap {stock : A → ℕ} {pins : Finset S} {record : S → S} {x y z : S}
    (g : Shuffle col) (_hswap : g.val = Equiv.swap y z)
    (hfix : ∀ i ∈ pins, g.val i = i) (hxfix : g.val x = x)
    (hrecord : ∀ u ∈ pins, record u ∈ pins)
    (P : MatchedAt (rev := rev) (col := col) (stock := stock) (pins := pins) (record := record) x) :
    MatchedAt (rev := rev) (col := col) (stock := stock) (pins := pins) (record := record) x := by
  let Q := P.val.val.val
  let R := Q.relabel g
  have hc : R.stock = stock := (Q.relabel_stock g).trans P.val.val.property
  have hh (u : S) (hu : u ∈ pins) : R.mate u = record u := by
    have hp := pairing_mate_relabel Q g u
    rw [hfix u hu,P.val.property u hu,hfix (record u) (hrecord u hu)] at hp
    exact hp
  refine ⟨⟨⟨R,hc⟩,hh⟩,(pairing_nonhole_iff R x).mpr ?_⟩
  have hm := pairing_mate_relabel Q g x
  rw [hxfix] at hm
  have hQ := (pairing_nonhole_iff Q x).mp P.property
  intro he
  exact hQ (g.val.injective (hm.symm.trans (he.trans hxfix.symm)))

omit [Fintype A] in
theorem matchedSwap_involutive {stock : A → ℕ} {pins : Finset S} {record : S → S} {x y z : S}
    (g : Shuffle col) (hswap : g.val = Equiv.swap y z)
    (hfix : ∀ i ∈ pins, g.val i = i) (hxfix : g.val x = x)
    (hrecord : ∀ u ∈ pins, record u ∈ pins) :
    Function.Involutive (matchedSwap (rev := rev) (stock := stock) g hswap hfix hxfix hrecord) := by
  intro P
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply Pairing.ext
  intro a b
  change ((P.val.val.val.relabel g).relabel g).adj a b ↔ P.val.val.val.adj a b
  simp [Pairing.relabel,hswap,Equiv.swap_apply_self]

/-- Uniformity comes from swapping two possible unseen partners in the
same true conditioned matching fibre, not from a new matching draw. -/
theorem uniform_pinned_local_partner {stock : A → ℕ} {pins : Finset S} {record : S → S}
    (x : S) (hx : x ∉ pins) (hdiff : rev (col x) ≠ col x)
    (hrecord : ∀ u ∈ pins, record u ∈ pins)
    [Nonempty (MatchedAt (rev := rev) (col := col) (stock := stock) (pins := pins)
      (record := record) x)]
    [Nonempty (UnseenPartner rev col pins x)] (f : UnseenPartner rev col pins x → ℝ) :
    Probe.avg (Probe.uniform (MatchedAt (stock := stock) (record := record) x)) (fun P =>
      f (physicalMate x hx hrecord P)) =
      Probe.avg (Probe.uniform (UnseenPartner rev col pins x)) f := by
  apply uniform_image
  intro y z
  let g := swapColour (y.property.1.trans z.property.1.symm)
  have hswap : g.val = Equiv.swap y.val z.val := rfl
  have hfix (i : S) (hi : i ∈ pins) : g.val i = i := by
    rw [hswap,Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => y.property.2 (h ▸ hi)
    · exact fun h => z.property.2 (h ▸ hi)
  have hxfix : g.val x = x := by
    rw [hswap,Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => hdiff (y.property.1.symm.trans (congrArg col h).symm)
    · exact fun h => hdiff (z.property.1.symm.trans (congrArg col h).symm)
  let e := (matchedSwap_involutive (rev := rev) (stock := stock) g hswap hfix hxfix hrecord).toPerm
  apply @Fintype.card_congr _ _
    (@Subtype.fintype _ _ (fun a => Classical.propDecidable _) _)
    (@Subtype.fintype _ _ (fun a => Classical.propDecidable _) _) (Equiv.subtypeEquiv e ?_)
  intro P
  have hm (Q : MatchedAt (rev := rev) (col := col) (stock := stock) (pins := pins) (record := record) x) :
      (physicalMate x hx hrecord (e Q)).val = g.val (physicalMate x hx hrecord Q).val := by
    have ht := pairing_mate_relabel Q.val.val.val g x
    rw [hxfix] at ht
    exact ht
  change physicalMate x hx hrecord P = y ↔ physicalMate x hx hrecord (e P) = z
  rw [← Subtype.val_inj,← Subtype.val_inj,hm,hswap]
  constructor
  · intro h
    simp [h]
  · intro h
    exact (Equiv.swap y.val z.val).injective (h.trans (Equiv.swap_apply_left y.val z.val).symm)


/-- Revealing a history event in an actually uniform pool produces the
uniform law on its surviving physical states. This identifies the fibre
law above with ordinary conditioning, including arbitrary bounded probes
of the same hidden matching. -/
theorem uniform_actual_history_fibre {X : Type} [Fintype X] [Nonempty X]
    (P : X → Prop) [Nonempty {x // P x}] (f : X → ℝ) :
    Probe.avg (Response.ER.Pins.after (Probe.uniform X) (keep P)) f =
      Probe.avg (Probe.uniform {x // P x}) (fun x => f x.val) := by
  let N := (Fintype.card X : ℝ)
  let M := (Fintype.card {x // P x} : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hp : Response.ER.Pins.prob (Probe.uniform X) (keep P) = M/N := by
    rw [prob_keep]
    simp [Probe.uniform,M,N,div_eq_mul_inv]
  have h := Response.ER.Pins.bayes (Probe.uniform X) (keep P) f
  rw [hp,mass_keep] at h
  apply mul_left_cancel₀ ((div_pos hM hN).ne')
  rw [h]
  simp only [Probe.uniform, Probe.avg]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  change N⁻¹ * f u.val = M / N * (M⁻¹ * f u.val)
  field_simp

#print axioms uniform_actual_history_fibre
#print axioms pairing_mate_relabel
#print axioms matchedSwap_involutive
#print axioms uniform_pinned_local_partner
end Response.SATModel.EnergyBridge

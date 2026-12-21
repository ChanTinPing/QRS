module

public import CriticalQueryPhysicalIntegerHsq
@[expose] public section

/-! Read the ordinary offspring count from the same uncolored physical
bit query used in the Hellinger bound. For a large enough count window
this observable is the exact cardinality, not an auxiliary clipped map. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem physical_bits_law_is_slice_projection (U : Finset V) (k : ℕ)
    (xs : List V) (hk : k≤U.card) :
    bitsLaw U k xs hk=mapLaw (retainedSliceLaw U k hk) (readBits xs) := by
  classical
  apply eqLaw_of_mass
  funext w
  let P := retainedSliceLaw U k hk
  have h : (mapLaw P (readBits xs)).mass w=
      pathMean P (fun s=>if readBits xs s=w then 1 else 0) := by
    change (∑ s,if readBits xs s=w then P.mass s else 0)=_
    unfold pathMean
    simp only [mul_ite,mul_one,mul_zero]
  rw [h,pathMean_sliceLaw]
  change bitsMass U k xs w = _
  simp only [bitsMass]
  apply congrArg (sliceMean U k)
  funext S
  split <;> simp_all

def decodeUncoloredCount (W : ℕ) (s : Option Empty→Option (Fin (W+2))) : Fin (W+3) :=
  ⟨decodeWindow (s none),by
    cases h : s none with
    | none => simp only [decodeWindow]; omega
    | some b => exact b.isLt.trans (Nat.lt_succ_self _)⟩

theorem decode_uncolored_is_total (W : ℕ) (s : Option Empty→Option (Fin (W+2))) :
    (decodeUncoloredCount W s).val=visibleBirthCount s := by
  unfold decodeUncoloredCount visibleBirthCount
  rw [Fintype.sum_option,Fintype.sum_empty,add_zero]

def offspringCountWindow (W : ℕ) (S : Finset V) : Fin (W+3) :=
  ⟨min (W+2) S.card,(min_le_left _ _).trans_lt (Nat.lt_succ_self _)⟩

theorem physical_integer_count_readout (U : Finset V) (k : ℕ) (xs : List V)
    (hk : k≤U.card) (hn : xs.Nodup) (W : ℕ) (hW : xs.length≤W+2) :
    mapLaw (trueReadSubset U k hk xs.toFinset) (offspringCountWindow W) =
      mapLaw (mapLaw (bitsLaw U k xs hk) (markedEval (uncoloredCountTag xs.length) W))
        (decodeUncoloredCount W) := by
  classical
  rw [physical_bits_law_is_slice_projection, trueReadSubset,
    map_comp_law,map_comp_law,map_comp_law]
  congr 1
  funext S
  apply Fin.ext
  change min (W+2) (S∩xs.toFinset).card=
    (decodeUncoloredCount W (markedEval (uncoloredCountTag xs.length) W (readBits xs S))).val
  rw [decode_uncolored_is_total,visibleBirthCount_of_marked W xs S hn
    (by
      apply le_trans (card_le_card (show xs.toFinset∩S⊆xs.toFinset from inter_subset_left))
      rw [List.toFinset_card_of_nodup hn]
      exact hW),inter_comm S, Nat.min_eq_right]
  apply le_trans (card_le_card (show xs.toFinset∩S⊆xs.toFinset from inter_subset_left))
  rwa [List.toFinset_card_of_nodup hn]

theorem physical_integer_count_actual_law_hsq
    (U : Finset V) (k : ℕ) (xs : List V) (hn : xs.Nodup)
    (hu : ∀ x∈xs,x∈U) (hm : xs.length<U.card) (hk : k+1<U.card)
    (R W : ℕ) (hW : xs.length≤W+2) (p h : ℝ) (hp : 0<p) (hp1 : p<1) (hh : 0<h) :
    let q := ((k:ℝ)+1)/U.card
    h≤(xs.length:ℝ)*q → h≤(R:ℝ)*p →
    hsq (mapLaw (trueReadSubset U (k+1) hk.le xs.toFinset) (offspringCountWindow W))
      (mapLaw (mapLaw (iid p hp.le hp1.le R) (markedEval (uncoloredCountTag R) W))
        (decodeUncoloredCount W))≤
      16*((xs.length:ℝ)/((U.card:ℝ)-xs.length))+8*xs.length*q^2+2*R*p^2+
        ((xs.length:ℝ)*q-(R:ℝ)*p)^2/h := by
  dsimp only
  intro hq hR
  rw [physical_integer_count_readout U (k+1) xs hk.le hn W hW]
  exact (hsq_mapLaw _ _ (decodeUncoloredCount W)).trans
    (physical_integer_count_hsq U k xs hn hu hm hk R W p h hp hp1 hh hq hR)

#print axioms physical_integer_count_actual_law_hsq
end
end JSP960.CriticalQuery.FixedSample

module

public import CriticalQueryPhysicalIntegerReadout
@[expose] public section

/-! The comparison readout counts the literal positive bits of the
reference iid row, up to the declared cap. It can therefore be reused
as the finite kernel of a lifted reference offspring process. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

def clippedPhysicalBitCount (W m : ℕ) (w : Path Bool m) : Fin (W+3) :=
  ⟨min (W+2) (∑ i : Fin m, if pathEquiv Bool m w i then 1 else 0),
   (min_le_left _ _).trans_lt (Nat.lt_succ_self _)⟩

theorem physical_uncolored_bit_count (W m : ℕ) (w : Path Bool m) :
    decodeUncoloredCount W (markedEval (uncoloredCountTag m) W w)=
      clippedPhysicalBitCount W m w := by
  classical
  apply Fin.ext
  let c := uncoloredCountTag m
  let z : Path (Option (Fin (W+2))) m := mapPath (bitToWindow W) _ w
  change decodeWindow (countFold W (bucketSize c none) ((reshape _ (colorBuckets c) z) none))=_
  erw [decode_countFold]
  let f : {j : Fin m // c j=(none : Option Empty)} ≃ Fin (bucketSize c none) :=
    Fintype.equivFin _
  have ht (j : Fin (bucketSize c none)) :
      decodeWindow (pathEquiv _ (bucketSize c none) ((reshape _ (colorBuckets c) z) none) j) =
        if pathEquiv Bool m w (f.symm j).1 then 1 else 0 := by
    let j' := (f.symm j).1
    simp only [reshape,Equiv.coe_fn_mk,bucketSize]
    erw [Equiv.apply_symm_apply]
    change decodeWindow (pathEquiv _ m (mapPath (bitToWindow W) m w) j') =
      if pathEquiv Bool m w j' then 1 else 0
    rw [pathEquiv_mapPath]
    cases h : pathEquiv Bool m w j' <;> simp [bitToWindow,decodeWindow]
  simp_rw [ht]
  change min (W+2) (∑ j : Fin (bucketSize c none),
      if pathEquiv Bool m w (f.symm j).1 then 1 else 0)=
    min (W+2) (∑ j : Fin m,if pathEquiv Bool m w j then 1 else 0)
  congr 1
  let g : {j : Fin m // c j=(none : Option Empty)} ≃ Fin m :=
    {toFun := Subtype.val
     invFun := fun j=>⟨j,rfl⟩
     left_inv := fun _=>rfl
     right_inv := fun _=>rfl}
  exact Fintype.sum_equiv (f.symm.trans g) _ _ (fun _=>rfl)

def iidPhysicalOffspring (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (R W : ℕ) :
    FiniteLaw (Fin (W+3)) :=
  mapLaw (iid p hp hp1 R) (clippedPhysicalBitCount W R)

theorem physical_integer_count_vs_iid_offspring_hsq
    {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (k : ℕ) (xs : List V) (hn : xs.Nodup)
    (hu : ∀ x∈xs,x∈U) (hm : xs.length<U.card) (hk : k+1<U.card)
    (R W : ℕ) (hW : xs.length≤W+2) (p h : ℝ) (hp : 0<p) (hp1 : p<1) (hh : 0<h) :
    let q := ((k:ℝ)+1)/U.card
    h≤(xs.length:ℝ)*q → h≤(R:ℝ)*p →
    hsq (mapLaw (trueReadSubset U (k+1) hk.le xs.toFinset) (offspringCountWindow W))
      (iidPhysicalOffspring p hp.le hp1.le R W)≤
      16*((xs.length:ℝ)/((U.card:ℝ)-xs.length))+8*xs.length*q^2+2*R*p^2+
        ((xs.length:ℝ)*q-(R:ℝ)*p)^2/h := by
  dsimp only
  intro hq hR
  have H := physical_integer_count_actual_law_hsq U k xs hn hu hm hk R W hW p h hp hp1 hh hq hR
  rw [map_comp_law] at H
  simpa only [Function.comp_def,physical_uncolored_bit_count,iidPhysicalOffspring] using H

#print axioms physical_integer_count_vs_iid_offspring_hsq
end
end JSP960.CriticalQuery.FixedSample


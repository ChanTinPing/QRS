module

public import TrueFourCycleRestoreActualPackedIdentity
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog
open scoped Classical
noncomputable section

theorem restore_named_mark_measurable {off : Offer→Bool} {os : List Offer} (T : Offer) :
    Measurable (fun z : RestoreNamed off os→ℝ=>restoreNamedMark z T) := by
  by_cases h : T∈os.toFinset ∧ off T=true
  · simpa only [restoreNamedMark,dite_eq_left h] using measurable_pi_apply
      (⟨⟨T,h.1⟩,h.2⟩ : RestoreNamed off os)
  · simp only [restoreNamedMark,dite_eq_right h]
    exact measurable_const

theorem restore_physical_private_life_measurable {g : Graph} {J : ℕ}
    (e : Fin J ↪ HostEdge g) (a : Edge) :
    Measurable (fun z : Fin J→ℝ=>restorePhysicalPrivateLife e z a) := by
  cases h : restorePrivateSlot e a
  · simp only [restorePhysicalPrivateLife,h,Option.map_none,Option.getD_none]
    exact measurable_const
  · simpa only [restorePhysicalPrivateLife,h,Option.map_some,Option.getD_some] using measurable_pi_apply _

set_option maxHeartbeats 800000 in
theorem restore_packed_score_measurable {X : Type*} [MeasurableSpace X]
    (q : ℝ) (keep : Fin 4→Bool) (life : Fin 4→X→ℝ) (chord t s : X→ℝ)
    (onL onR : Bool) (hLife : ∀ i,Measurable (life i))
    (hCh : Measurable chord) (ht : Measurable t) (hs : Measurable s) :
    Measurable (fun x=>restorePackedRimScore q keep (fun i=>life i x) (chord x) (t x) (s x) onL onR) := by
  let E₀ (i : Fin 4) : Set X := {x | keep i=true ∧ 1<life i x}
  let G : Set X := {x | onL=true ∧ t x<life 0 x ∧ t x<life 1 x ∧ t x<chord x}
  let H : Set X := {x | onR=true ∧ s x<life 2 x ∧ s x<life 3 x ∧ s x<chord x}
  let Earlier : Set X := {x | t x<s x}
  let W := G∩(Hᶜ∪Earlier)
  let V := H∩(Gᶜ∪Earlierᶜ)
  have hE₀ (i : Fin 4) : MeasurableSet (E₀ i) :=
    (MeasurableSet.const _).inter (measurableSet_lt measurable_const (hLife i))
  have hG : MeasurableSet G := (MeasurableSet.const _).inter ((measurableSet_lt ht (hLife 0)).inter
      ((measurableSet_lt ht (hLife 1)).inter (measurableSet_lt ht hCh)))
  have hH : MeasurableSet H := (MeasurableSet.const _).inter ((measurableSet_lt hs (hLife 2)).inter
      ((measurableSet_lt hs (hLife 3)).inter (measurableSet_lt hs hCh)))
  have hEarlier : MeasurableSet Earlier := measurableSet_lt ht hs
  have hW : MeasurableSet W := hG.inter (hH.compl.union hEarlier)
  have hV : MeasurableSet V := hH.inter (hG.compl.union hEarlier.compl)
  let x (i : Fin 4) : X→ℝ := (E₀ i).indicator (fun _=>(1:ℝ))
  let l (z : X) := (x 0 z-q)*(x 1 z-q)
  let r (z : X) := (x 2 z-q)*(x 3 z-q)
  have hx (i : Fin 4) : Measurable (x i) := measurable_const.indicator (hE₀ i)
  have hl : Measurable l := ((hx 0).sub measurable_const).mul ((hx 1).sub measurable_const)
  have hr : Measurable r := ((hx 2).sub measurable_const).mul ((hx 3).sub measurable_const)
  have hh : Measurable (fun z=>(if z∈W then q*q else l z)*(if z∈V then q*q else r z)-l z*r z) :=
    ((Measurable.ite hW measurable_const hl).mul (Measurable.ite hV measurable_const hr)).sub (hl.mul hr)
  convert hh using 1
  funext z
  have hx' (i : Fin 4) : bit (keep i && decide (1<life i z))=x i z := by
    cases hk : keep i <;> by_cases h : 1<life i z <;> simp [x,E₀,bit,hk,h]
  have hL : (onL && decide (t z<life 0 z ∧ t z<life 1 z ∧ t z<chord z))=decide (z∈G) := by
    change _ = decide (onL=true ∧ t z<life 0 z ∧ t z<life 1 z ∧ t z<chord z)
    cases onL <;> simp
  have hR : (onR && decide (s z<life 2 z ∧ s z<life 3 z ∧ s z<chord z))=decide (z∈H) := by
    change _ = decide (onR=true ∧ s z<life 2 z ∧ s z<life 3 z ∧ s z<chord z)
    cases onR <;> simp
  unfold restorePackedRimScore
  dsimp only
  rw [hx' 0,hx' 1,hx' 2,hx' 3,hL,hR]
  change restoreRimTwoIncrement q (x 0 z) (x 1 z) (x 2 z) (x 3 z)
    (decide (z∈G)) (decide (z∈H)) (decide (z∈Earlier))=_
  by_cases hg : z∈G <;> by_cases hh : z∈H <;> by_cases he : z∈Earlier <;>
    simp [restoreRimTwoIncrement,restoreRimTwoScore,restoreRimPair,restoreWinsLeft,restoreWinsRight,
      W,V,hg,hh,he,l,r]

end
end JSP960.TrueFourCycle

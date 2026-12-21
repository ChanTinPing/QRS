module

public import CriticalQueryActualLateNativeMixtureTV
public import CriticalQueryActualLateNativeStopWeights
@[expose] public section

/-! A common finite output canvas for a host-adaptive sample size.
The size is recorded, so the canvas loses no selected graph identity. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly
open scoped Topology
noncomputable section

abbrev NativeQueryCanvas (n : ℕ) := Option (Fin (n+1) × Finset (Fin n × Fin n))

def nativeCanvasLift {k n : ℕ} (h : k≤n) (E : Finset (Fin k×Fin k)) : NativeQueryCanvas n :=
  some (⟨k,Nat.lt_succ_of_le h⟩,E.image (Prod.map (Fin.castLE h) (Fin.castLE h)))

theorem native_canvas_lift_injective {k n : ℕ} (h : k≤n) :
    Function.Injective (nativeCanvasLift h) := by
  intro E F hEF
  have he : E.image (Prod.map (Fin.castLE h) (Fin.castLE h))=
      F.image (Prod.map (Fin.castLE h) (Fin.castLE h)) := by
    unfold nativeCanvasLift at hEF
    exact congrArg Prod.snd (Option.some.inj hEF)
  have hi : Function.Injective (Prod.map (Fin.castLE h) (Fin.castLE h)) := by
    intro x y hxy
    apply Prod.ext
    · apply Fin.ext; exact congrArg (fun p : Fin n × Fin n=>p.1.val) hxy
    · apply Fin.ext; exact congrArg (fun p : Fin n × Fin n=>p.2.val) hxy
  ext x
  constructor
  · intro hx
    have hh : Prod.map (Fin.castLE h) (Fin.castLE h) x∈F.image (Prod.map (Fin.castLE h) (Fin.castLE h)) := by
      rw [←he]; exact mem_image_of_mem _ hx
    obtain ⟨y,hy,heq⟩ := mem_image.mp hh
    rwa [hi heq] at hy
  · intro hx
    have hh : Prod.map (Fin.castLE h) (Fin.castLE h) x∈E.image (Prod.map (Fin.castLE h) (Fin.castLE h)) := by
      rw [he]; exact mem_image_of_mem _ hx
    obtain ⟨y,hy,heq⟩ := mem_image.mp hh
    rwa [hi heq] at hy

def nativeCanvasInvalid (n : ℕ) : FiniteLaw (NativeQueryCanvas n) where
  mass x := if x=none then 1 else 0
  nonneg _ := by split <;> norm_num
  total := by simp

def nativeActualTerminalQ (n : ℕ) (z : OriginalRank n) : ℝ :=
  FixedRawHostWindow.mean (terminalSampleHost n z)/((n:ℝ)-1)

def nativeActualTerminalEnergy (n : ℕ) (z : OriginalRank n) : ℝ :=
  let G := terminalSampleHost n z
  (euclid (fun x=>degreeReal G x-FixedRawHostWindow.mean G))^2

structure NativeTunedValidity (n : ℕ) (z : OriginalRank n) (t : ℝ) : Prop where
  nonempty : 0<n
  fits : nativeDensityTunedSize n z t≤n
  ratePos : 0<nativeActualTerminalQ n z
  rateLtOne : nativeActualTerminalQ n z<1

theorem NativeTunedValidity.fitsRoster {n : ℕ} {z : OriginalRank n} {t : ℝ}
    (V : NativeTunedValidity n z t) : nativeDensityTunedSize n z t≤(univ : Finset (Fin n)).card := by
  simpa only [Finset.card_univ,Fintype.card_fin] using V.fits

def nativeTunedActualKernel (n : ℕ) (z : OriginalRank n) (t : ℝ) :
    FiniteLaw (NativeQueryCanvas n) := by
  classical
  exact if h : NativeTunedValidity n z t then
    mapLaw (nativeHostHoleLabelledLaw (terminalSampleHost n z) univ
      (nativeDensityTunedSize n z t) h.fitsRoster ⟨0,h.nonempty⟩)
      (nativeCanvasLift h.fits)
  else nativeCanvasInvalid n

def nativeTunedReferenceKernel (n : ℕ) (z : OriginalRank n) (t : ℝ) :
    FiniteLaw (NativeQueryCanvas n) := by
  classical
  exact if h : NativeTunedValidity n z t then
    mapLaw (nativeERResidualOrdinalLaw (nativeDensityTunedSize n z t) (nativeActualTerminalQ n z)
      h.ratePos h.rateLtOne) (nativeCanvasLift h.fits)
  else nativeCanvasInvalid n

def nativeTunedStoppedHoleDebt (n : ℕ) (z : OriginalRank n) (a t : ℝ) : ℝ := by
  classical
  exact if h : NativeTunedValidity n z t then
    let T := nativeDensityTunedHorizon n a
    nativeActualStopHoleTV (terminalSampleHost n z)
      (initCanonical univ (nativeDensityTunedSize n z t) h.fitsRoster) n
      (nativeLateStart T) T ⟨0,h.nonempty⟩ (nativeActualTerminalQ n z) h.ratePos h.rateLtOne
  else 0

theorem native_tuned_stopped_hole_debt_nonneg (n : ℕ) (z : OriginalRank n) (a t : ℝ) :
    0≤nativeTunedStoppedHoleDebt n z a t := by
  classical
  unfold nativeTunedStoppedHoleDebt
  split
  · unfold nativeActualStopHoleTV pathMean
    apply sum_nonneg
    intro j _
    apply sum_nonneg
    intro w _
    apply mul_nonneg (FiniteLaw.nonneg _ _)
    dsimp only
    split
    · apply halfMassL1_nonneg
    · exact le_rfl
  · exact le_rfl

theorem native_tuned_stopped_hole_debt_le_one (n : ℕ) (z : OriginalRank n) (a t : ℝ) :
    nativeTunedStoppedHoleDebt n z a t≤1 := by
  classical
  unfold nativeTunedStoppedHoleDebt
  split
  next h =>
    unfold nativeActualStopHoleTV
    apply native_stop_hole_average_bill
    · intro x
      have H := card_le_card (subset_univ (hostHits (terminalSampleHost n z) x (univ : Finset (Fin n))))
      simp only [Finset.card_univ,Fintype.card_fin] at H
      exact H.trans (Nat.le_add_right n 2)
    · norm_num
    · intro j _ w _ _
      apply native_halfMassL1_unit
  · norm_num

#print axioms native_canvas_lift_injective
#print axioms native_tuned_stopped_hole_debt_le_one
end
end JSP960.CriticalQuery.FixedSample

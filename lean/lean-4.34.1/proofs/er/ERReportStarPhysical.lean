module

public import ERReportNominalWords
public import ERReportOldBand
@[expose] public section

/-! The replaced tape coordinate is the same set of original
physical sockets used by the cut and the old-only guard. -/
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph hiding Slots
open Response.SATGraph.Pairing Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A] {l k j : ℕ}

def physicalBlockIndex (l j : ℕ) : Fin j × Slots (B l) ≃ Slots (j*B l) :=
  (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl Bool))

def physicalStarPort (i : Fin j) (z : Z l) (s : Fin (count z)) (b : Fin (z.val+1)) :
    Slots (j*B l) :=
  physicalBlockIndex l j (i,(positions z).symm (s,b))

def actualStarAddresses (i : Fin j) (z : Z l) (s : Fin (count z)) :
    Finset (Slots (j*B l)) := univ.image (physicalStarPort i z s)

def replaceTrueStar (i : Fin j) (z : Z l) (s : Fin (count z))
    (x : Input l A k j) (old : Fin (count z) → Star l A k z) (w : Star l A k z) :
    Input l A k j := Function.update x i (z,starTape z (Function.update old s w))

omit [Fintype A] in
theorem replace_true_port_read (i : Fin j) (z : Z l) (s : Fin (count z))
    (x : Input l A k j) (old : Fin (count z) → Star l A k z) (w : Star l A k z)
    (b : Fin (z.val+1)) :
    labels (replaceTrueStar i z s x old w) (physicalStarPort i z s b) = (w b).tag := by
  unfold labels stageTag physicalStarPort replaceTrueStar
  change (((Function.update x i (z,starTape z (Function.update old s w)))
      ((physicalBlockIndex l j).symm (physicalBlockIndex l j (i,(positions z).symm (s,b)))).1).2
      ((physicalBlockIndex l j).symm (physicalBlockIndex l j (i,(positions z).symm (s,b)))).2).tag = _
  simp [starTape]

omit [Fintype A] in
theorem replace_true_outside_read (i : Fin j) (z : Z l) (s : Fin (count z))
    (x : Input l A k j) (old : Fin (count z) → Star l A k z)
    (w v : Star l A k z) (a : Slots (j*B l)) (h : a ∉ actualStarAddresses i z s) :
    labels (replaceTrueStar i z s x old w) a = labels (replaceTrueStar i z s x old v) a := by
  let u := (physicalBlockIndex l j).symm a
  change (((replaceTrueStar i z s x old w) u.1).2 u.2).tag =
    (((replaceTrueStar i z s x old v) u.1).2 u.2).tag
  unfold replaceTrueStar
  by_cases h₁ : u.1 = i
  · rw [h₁,Function.update_self,Function.update_self]
    have h₂ : (positions z u.2).1 ≠ s := by
      intro hx
      apply h
      refine mem_image.mpr ⟨(positions z u.2).2,mem_univ _,?_⟩
      unfold physicalStarPort
      have hpair : (s,(positions z u.2).2) = positions z u.2 := Prod.ext hx.symm rfl
      rw [hpair,(positions z).symm_apply_apply,← h₁]
      exact (physicalBlockIndex l j).apply_symm_apply a
    simp [starTape,Function.update_of_ne h₂]
  · rw [Function.update_of_ne h₁,Function.update_of_ne h₁]

omit [Fintype A] in
theorem replace_true_old_word (i : Fin j) (z : Z l) (s : Fin (count z))
    (x : Input l A k j) (old : Fin (count z) → Star l A k z)
    (w v : Star l A k z) :
    keptWord (actualStarAddresses i z s) (labels (replaceTrueStar i z s x old w)) =
      keptWord (actualStarAddresses i z s) (labels (replaceTrueStar i z s x old v)) := by
  ext a
  exact replace_true_outside_read i z s x old w v a.val a.property

theorem replace_true_old_guard (i : Fin j) (z : Z l) (s : Fin (count z))
    (x : Input l A k j) (old : Fin (count z) → Star l A k z)
    (w v : Star l A k z) {n : ℕ} (rev : A → A) (p : Probe.Law A) (a : ℝ)
    (req : Fin n → A) :
    oldBandEvent (rev:=rev) (actualStarAddresses i z s) labels p a (replaceTrueStar i z s x old w,req) =
      oldBandEvent (rev:=rev) (actualStarAddresses i z s) labels p a (replaceTrueStar i z s x old v,req) := by
  unfold oldBandEvent
  rw [replace_true_old_word i z s x old w v]

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.replace_true_port_read
#print axioms Response.ERLower.ReportFixed.replace_true_old_word
#print axioms Response.ERLower.ReportFixed.replace_true_old_guard

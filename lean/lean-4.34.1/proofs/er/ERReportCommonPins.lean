module

public import ERReportPinEncoding
public import ERReportRootPhysical
@[expose] public section
/-! The original full pin list and the old-address pin list can be
coupled with their exact respective iid address laws. A full draw that
lands in the retained set keeps its literal address and queried colour;
only a removed address is redrawn. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {S A : Type} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
  (R : Finset S) [Nonempty (OldSlots R)]

def keepAddress (x : OldSlots R × A) : S × A := (x.1.val,x.2)

def redrawRemoved (x : S × A) : Probe.Law (OldSlots R × A) :=
  if h : x.1 ∉ R then atom (⟨x.1,h⟩,x.2) else Probe.uniform (OldSlots R × A)

omit [Nonempty S] in
theorem redrawRemoved_kept (x : S × A) (h : x.1 ∉ R) :
    redrawRemoved R x = atom (⟨x.1,h⟩,x.2) := by simp [redrawRemoved,h]

/-- Exact uniformity after resampling removed addresses. No assumption on
the hidden letter or on the reply is involved. -/
theorem redrawRemoved_uniform :
    SATGraph.mix (Probe.uniform (S × A)) (redrawRemoved R) = Probe.uniform (OldSlots R × A) := by
  classical
  let L := SATGraph.mix (Probe.uniform (S × A)) (redrawRemoved R)
  have keep_inj : Function.Injective (keepAddress R (A:=A)) :=
    fun _ _ e => Prod.ext
      (Subtype.ext (congrArg (fun x : S × A => x.1) e))
      (congrArg (fun x : S × A => x.2) e)
  have row (x : S × A) (y : OldSlots R × A) :
      (redrawRemoved R x).w y =
        (if x = keepAddress R y then 1 else 0) +
          if x.1 ∈ R then (Probe.uniform (OldSlots R × A)).w y else 0 := by
    by_cases h : x.1 ∈ R
    · have hx : x ≠ keepAddress R y := by
        intro e
        have h' := congrArg Prod.fst e
        apply y.1.property
        change x.1 = y.1.val at h'
        rwa [← h']
      simp [redrawRemoved,h,hx]
    · have e : ((⟨x.1,h⟩,x.2) : OldSlots R × A) = y ↔ x = keepAddress R y :=
        ⟨fun hh => congrArg (keepAddress R) hh,fun hh => keep_inj hh⟩
      simp [redrawRemoved,h,atom,e]
  have flat (y y' : OldSlots R × A) : L.w y = L.w y' := by
    simp only [L,SATGraph.mix,avg,Probe.uniform,row,mul_add,sum_add_distrib,mul_ite,sum_ite_eq',mem_univ,ite_true,
      mul_one,mul_zero]
  apply law_weights
  intro y
  have total := L.total
  have e : (Fintype.card (OldSlots R × A):ℝ) * L.w y = 1 := by
    rw [← total]
    simp only [flat _ y,sum_const,card_univ,nsmul_eq_mul]
  have hp : 0 < (Fintype.card (OldSlots R × A):ℝ) := by exact_mod_cast Fintype.card_pos
  change L.w y = (Fintype.card (OldSlots R × A):ℝ)⁻¹
  rw [← one_div,eq_div_iff hp.ne',mul_comm]
  exact e

def pairedAddress : Probe.Law ((S × A) × (OldSlots R × A)) :=
  joint (Probe.uniform (S × A)) (redrawRemoved R)

theorem pairedAddress_left :
    push (pairedAddress (A:=A) R) Prod.fst = Probe.uniform (S × A) := by
  apply law_ext
  intro f
  rw [avg_push,pairedAddress,avg_joint]
  simp only [avg_const]

theorem pairedAddress_right :
    push (pairedAddress (A:=A) R) Prod.snd = Probe.uniform (OldSlots R × A) := by
  apply law_ext
  intro f
  rw [avg_push,pairedAddress,avg_joint]
  change avg (Probe.uniform (S × A)) (fun x => avg (redrawRemoved R x) f) = _
  rw [← SATGraph.avg_mix,redrawRemoved_uniform]

/-- The exact joint list, with both genuine iid pin address marginals. -/
theorem paired_pin_lists (t : ℕ) :
    push (iid (pairedAddress (A:=A) R) (Fin t)) (fun r j => (r j).1) =
      iid (Probe.uniform (S × A)) (Fin t) ∧
    push (iid (pairedAddress (A:=A) R) (Fin t)) (fun r j => (r j).2) =
      iid (Probe.uniform (OldSlots R × A)) (Fin t) := by
  constructor
  · simpa only [pairedAddress_left,Function.comp_def] using (push_iid (I := Fin t) (pairedAddress (A:=A) R) Prod.fst)
  · simpa only [pairedAddress_right,Function.comp_def] using (push_iid (I := Fin t) (pairedAddress (A:=A) R) Prod.snd)

theorem paired_address_agrees (z : (S × A) × (OldSlots R × A))
    (h : 0 < (pairedAddress (A:=A) R).w z) (h₀ : z.1.1 ∉ R) :
    z.1 = keepAddress R z.2 := by
  unfold pairedAddress at h
  change 0 < (Probe.uniform (S × A)).w z.1 * (redrawRemoved R z.1).w z.2 at h
  rw [redrawRemoved_kept R z.1 h₀] at h
  by_contra hh
  have e : ((⟨z.1.1,h₀⟩, z.1.2) : OldSlots R × A) ≠ z.2 :=
    fun h => hh (congrArg (keepAddress R) h)
  simp [atom,e] at h

/-- The *entire* truthful pin histories agree in this coupling except
for a probability bounded by t times the removed-address fraction. -/
theorem common_truthful_pin_loss (w : S → A) (t : ℕ) :
    avg (iid (pairedAddress (A:=A) R) (Fin t)) (fun raw =>
      if (fun j => pinEncoding w (raw j).1) =
          (fun j => pinEncoding w (keepAddress R (raw j).2))
        then (0:ℝ) else 1) ≤
      (t:ℝ) * (R.card:ℝ) / Fintype.card S := by
  let q := pairedAddress (A:=A) R
  let B (z : (S × A) × (OldSlots R × A)) : ℝ :=
    if z.1 = keepAddress R z.2 then 0 else 1
  have event (a : Fin t → (S × A) × (OldSlots R × A)) :
      (if (fun j => pinEncoding w (a j).1) = (fun j => pinEncoding w (keepAddress R (a j).2))
        then (0:ℝ) else 1) ≤ ∑ j, B (a j) := by
    split
    · apply sum_nonneg
      intro j _
      unfold B
      split <;> norm_num
    · rename_i h
      have has : ∃ j, (a j).1 ≠ keepAddress R (a j).2 := by
        by_contra! h'
        exact h (funext (fun j => congrArg (pinEncoding w) (h' j)))
      obtain ⟨j,hj⟩ := has
      have ht := single_le_sum (s := (univ : Finset (Fin t))) (f := fun i => B (a i))
        (fun i _ => by unfold B; split <;> norm_num) (mem_univ j)
      simpa [B,hj] using ht
  refine (Probe.mono _ event).trans ?_
  rw [Probe.avg_sum]
  have means (j : Fin t) : avg (iid q (Fin t)) (fun a => B (a j)) = avg q B := by
    rw [Probe.refresh q j]
    simp only [Function.update_self,avg_const]
  change (∑ j : Fin t, avg (iid q (Fin t)) (fun a => B (a j))) ≤ _
  rw [sum_congr rfl (fun j _ => means j)]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let T (z : (S × A) × (OldSlots R × A)) : ℝ := if z.1.1 ∈ R then 1 else 0
  have hmax : avg q B ≤ avg q T := by
    unfold avg
    apply sum_le_sum
    intro z _
    obtain hz|hz := (q.nonneg z).eq_or_lt
    · simp [← hz]
    · apply mul_le_mul_of_nonneg_left _ hz.le
      by_cases hn : z.1.1 ∈ R
      · unfold B T
        rw [ite_eq_left hn]
        split <;> norm_num
      · have e := paired_address_agrees R z hz hn
        have hn' : (keepAddress R z.2).1 ∉ R := z.2.1.property
        simp [B,T,e,hn']
  refine hmax.trans_eq ?_
  have h := avg_push q Prod.fst (fun x : S × A => if x.1 ∈ R then (1:ℝ) else 0)
  rw [show push q Prod.fst = Probe.uniform (S × A) from pairedAddress_left R] at h
  exact h.symm.trans (uniform_slot_mass_if (A := A) R)

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.paired_pin_lists
#print axioms Response.ERLower.ReportFixed.paired_address_agrees

#print axioms Response.ERLower.ReportFixed.common_truthful_pin_loss

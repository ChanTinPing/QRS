module

public import ERPriceStability
public import ERReverseReveal
@[expose] public section

/-! On every active fibre the unobserved letter code is injective.
This controls support without counting the revealed histories. -/
noncomputable section
namespace Response.ERLower.Information
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph ReportFixed
open scoped Classical Topology

variable {A : Type} [Fintype A] {Γ : Channel A} {h : ℕ}

local instance : IsProbabilityMeasure Γ.val := Γ.property

variable {X : Type} [Fintype X] (K : Reader Γ) (B : Packet A X h)


def Reader.remap (r : A → A) : Reader Γ where
  read a := K.read (r a)
  nonneg a := K.nonneg (r a)
  scale a := K.scale (r a)

def Reader.knows {J : Type} (key : A → J) : Prop :=
  ∀ᵐ q ∂Γ.val, ∀ a b, K.read a q ≠ 0 → K.read b q ≠ 0 → key a = key b

variable {J : Type} {key : A → J}

theorem knows_original {p : Probe.Law A} (cal : Calibrated Γ p)
    (pos : ∀ a, 0 < p.w a) (reveal : Reveals Γ key) :
    (Reader.original cal pos).knows key := by
  refine reveal.mono fun q hq a b ha hb => hq a b ?_ ?_
  · exact fun hz => ha (by simp [Reader.original,hz])
  · exact fun hz => hb (by simp [Reader.original,hz])

theorem Reader.knows_remap (r : A → A) (keep : ∀ a, key (r a) = key a) (h : K.knows key) :
    (K.remap r).knows key := by
  refine h.mono fun q hq a b ha hb => ?_
  rw [← keep a,← keep b]
  exact hq _ _ ha hb

theorem small_of_code {Y : Type} [Fintype Y] (code : X → Y) (known : K.knows key)
    (dec : ∀ x y, B.law.w x ≠ 0 → B.law.w y ≠ 0 → code x = code y →
      (∀ i, key (B.request x i) = key (B.request y i)) → x = y)
    {M : ℕ} (size : Fintype.card Y ≤ M) :
    small K B M := by
  have good : ∀ᵐ q ∂Draw Γ h, ∀ i, ∀ a b, K.read a (q i) ≠ 0 →
      K.read b (q i) ≠ 0 → key a = key b := by
    refine ae_all_iff.mpr fun i => ?_
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin h => Γ.val) i).ae known
  refine good.mono fun q hq => le_trans ?_ size
  rw [← card_univ]
  apply card_le_card_of_injOn code (fun _ _ => mem_univ _)
  intro x hx y hy he
  obtain ⟨px,lx⟩ := mul_ne_zero_iff.mp (mem_filter.mp hx).2
  obtain ⟨py,ly⟩ := mul_ne_zero_iff.mp (mem_filter.mp hy).2
  exact dec x y px py he fun i => hq i _ _
    (prod_ne_zero_iff.mp lx i (mem_univ i)) (prod_ne_zero_iff.mp ly i (mem_univ i))

#print axioms small_of_code
end Response.ERLower.Information

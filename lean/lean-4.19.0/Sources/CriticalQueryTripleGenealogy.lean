module

public import CriticalQueryExposureOverlap
public import Mathlib.Algebra.Order.Field.GeomSum
@[expose] public section

/-!
# The key deterministic saving in the three-mark FIFO ledger
Two far live particles occupy the same or adjacent generations. The
additional mark can dirty at most one arm below their common ancestor; the
other already has a mixed-length private leg. One arm length is pinned
within an interval of three integers by the FIFO depth band.
-/
namespace JSP960.CriticalQuery.TripleGenealogy
open Finset
variable {I : Type*}
noncomputable section

def Beg (s t : List I) : Prop := ∃ r, t = s++r

theorem dirty_at_most_one (stem : List I) (x y : I) (w : List I) (hne : x ≠ y) :
    ¬ (Beg (stem++[x]) w ∧ Beg (stem++[y]) w) := by
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  rw [ha,List.append_assoc,List.append_assoc] at hb
  have hs := List.append_cancel_left hb
  exact hne ((List.cons.inj (show x::a = y::b from hs)).1)

theorem depth_band_two_long (stem : List I) (a b : List I) (x y : I) (Q : ℕ)
    (h12 : (stem++x::a).length ≤ (stem++y::b).length+1)
    (h21 : (stem++y::b).length ≤ (stem++x::a).length+1)
    (hfar : 2*Q+2 < (x::a).length+(y::b).length) :
    Q < (x::a).length ∧ Q < (y::b).length := by
  simp only [List.length_append,List.length_cons] at *
  omega

/-- On at least one side the entire LCA-to-mark arm has no third marked
branch in its child subtree and contains more than Q edges. Its first edge
may be kept distinct from the other occupied child and the remaining
at least Q edges are available for genuine mixing. -/
theorem clean_long_arm (stem : List I) (a b : List I) (x y : I) (w : List I) (Q : ℕ)
    (hne : x ≠ y) (h12 : (stem++x::a).length ≤ (stem++y::b).length+1)
    (h21 : (stem++y::b).length ≤ (stem++x::a).length+1)
    (hfar : 2*Q+2 < (x::a).length+(y::b).length) :
    (¬ Beg (stem++[x]) w ∧ Q ≤ a.length) ∨
      (¬ Beg (stem++[y]) w ∧ Q ≤ b.length) := by
  have ha := depth_band_two_long stem a b x y Q h12 h21 hfar
  simp only [List.length_cons] at ha
  by_cases hx : Beg (stem++[x]) w
  · exact Or.inr ⟨fun hy => dirty_at_most_one stem x y w hne ⟨hx,hy⟩,by omega⟩
  · exact Or.inl ⟨hx,by omega⟩

def depthBand (offset : ℤ) (l : ℕ) : Prop :=
  -1 ≤ (l : ℤ)+offset ∧ (l : ℤ)+offset ≤ 1

instance (offset : ℤ) : DecidablePred (depthBand offset) := fun l => by
  unfold depthBand; infer_instance

theorem depthBand_fiber_card (U : Finset ℕ) (offset : ℤ) :
    (U.filter (depthBand offset)).card ≤ 3 := by
  classical
  let f := fun l : ℕ => ((l : ℤ)+offset+1).toNat
  have hI (l : ℕ) (hl : l ∈ U.filter (depthBand offset)) :
      ((f l : ℕ) : ℤ) = (l : ℤ)+offset+1 := by
    have h := (mem_filter.mp hl).2
    unfold depthBand at h
    exact Int.toNat_of_nonneg (by omega)
  have hF : Set.MapsTo f ↑(U.filter (depthBand offset)) ↑(range 3) := by
    intro l hl
    have hh := (mem_filter.mp hl).2
    unfold depthBand at hh
    have h := hI l hl
    exact mem_range.mpr (by omega)
  have hi : Set.InjOn f ↑(U.filter (depthBand offset)) := by
    intro l hl m hm h
    have h1 := hI l hl
    have h2 := hI m hm
    omega
  have hc := card_le_card_of_injOn f hF hi
  simpa only [card_range] using hc

theorem pinned_arm_geom_le (U : Finset ℕ) (offset : ℤ) (ν : ℝ)
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1) :
    ∑ l ∈ U.filter (depthBand offset), ν^l ≤ 3 := by
  have hs := sum_le_sum (s := U.filter (depthBand offset)) (fun l _ =>
    show ν^l ≤ (1:ℝ) from pow_le_one₀ hν hν1)
  exact hs.trans (by
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast depthBand_fiber_card U offset)

#print axioms clean_long_arm
#print axioms pinned_arm_geom_le
end
end JSP960.CriticalQuery.TripleGenealogy


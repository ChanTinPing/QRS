module

public import TrueFourCycleIndependentOffFreshNativeTipCount
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Typed target for the genuine decoder: tip eligibility depends on
the decoded complete path. No rectangular product of host paths and
the pool of all gate types is substituted. -/
abbrev OffFreshPathTip (X Y : Type*) (paths : Finset X) (tips : X→Finset Y) :=
  Σ p : ↥paths, ↥(tips p.1)

theorem off_fresh_literal_roster_card_sigma {X Y Z : Type*}
    (roster : Finset Z) (paths : Finset X) (tips : X→Finset Y)
    (decode : ↥roster → OffFreshPathTip X Y paths tips)
    (encode : OffFreshPathTip X Y paths tips → ↥roster)
    (hDecode : Function.LeftInverse encode decode)
    (hEncode : Function.RightInverse encode decode) :
    (roster.card:ℝ)=∑ p∈paths,((tips p).card:ℝ) := by
  let E : ↥roster ≃ OffFreshPathTip X Y paths tips := ⟨decode,encode,hDecode,hEncode⟩
  have h₀ := Fintype.card_congr E
  have h₁ : roster.card = ∑ p∈paths,(tips p).card := by
    rw [Fintype.card_sigma] at h₀
    simp only [Fintype.card_coe] at h₀
    rw [Finset.univ_eq_attach] at h₀
    rw [h₀]
    exact Finset.sum_attach paths (fun p=>(tips p).card)
  exact_mod_cast h₁

/-- Exact decoding plus a uniform local tip bound produces the
relative marked cell count in the same native kernel. -/
theorem off_fresh_native_decoded_long_cell_relative {X Y Z : Type*}
    (roster : Finset Z) (paths : Finset X) (tips : X→Finset Y)
    (decode : ↥roster → OffFreshPathTip X Y paths tips)
    (encode : OffFreshPathTip X Y paths tips → ↥roster)
    (hDecode : Function.LeftInverse encode decode)
    (hEncode : Function.RightInverse encode decode)
    (m : ℕ) (h d D δ : ℝ)
    (hh : 0<h) (hd : 0<d) (hD : 0<D) (hδ : 0≤δ) (hδ' : δ≤1/2)
    (hDegree : |D-d|≤δ*d)
    (hPaths : |(paths.card:ℝ)-h^m/D|≤δ*(h^m/D))
    (hTips : ∀ p∈paths, |((tips p).card:ℝ)-h|≤δ*h) :
    |(roster.card:ℝ)-(h/d)*h^m|≤7*δ*((h/d)*h^m) := by
  rw [off_fresh_literal_roster_card_sigma roster paths tips decode encode hDecode hEncode]
  exact off_fresh_long_path_tip_relative paths (fun p=>(tips p).card) m h d D δ
    hh hd hD hδ hδ' hDegree hPaths hTips

#print axioms off_fresh_literal_roster_card_sigma
#print axioms off_fresh_native_decoded_long_cell_relative
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

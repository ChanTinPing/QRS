module

public import BookPrivateCavitySameMStaticTrueDegreeGateNormalized
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal BigOperators Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem degree_gate_normalized_log_hasDerivAt (C : Catalog (E := E) (T := T))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)] {B : ℝ} (hB₀ : 0≤B) (hB : ∀ e,(C.offers e).card≤B)
    (M : C(ClockWindow,(E×T)→ℝ)) (hM : Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 M))
    (h s : ℝ) (hh : 0<h) (hs : degreeGateTime h s∈Set.Ioo 0 1)
    (e : E) (hLocal : ∀ q∈C.offers e,q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q)) :
    let L := C.degreeGateNormalLog M h
    let J := degreeGateNormalHit M h
    HasDerivAt (L e)
      (1-h⁻¹*∑ q∈C.offers e,C.degreeGateChildWeight τ a e q*
        (Real.exp (L (C.left e q) s+L (C.right e q) s)/
          ((1-J e q s)*(1-J (C.left e q) q s)*(1-J (C.right e q) q s)))) s := by
  intro L J
  let D q := (C.degreeGateChildWeight τ a e q/h)*
    (Real.exp (L (C.left e q) s+L (C.right e q) s)/
      ((1-J (C.left e q) q s)*(1-J (C.right e q) q s)))
  have hDeriv (q : T) (hq : q∈C.offers e) : HasDerivAt (J e q) (D q) s :=
    degree_gate_normalized_hit_hasDerivAt C τ a hB₀ hB M hM h s hh hs e q (hLocal q hq).1 (hLocal q hq).2
  have hi (g : E) (q : T) : J g q s<1 := by
    have H := degree_gate_limit_hit_bounds C τ a M hM g q ⟨degreeGateTime h s,hs.1.le,hs.2.le⟩
    exact H.2.trans_lt hs.2
  have hD := degree_gate_regular_log_deriv (C.offers e) (J e) s D hDeriv (fun q _=>hi e q)
  convert hD using 1
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro q _
  dsimp only [D]
  have he : 1-J e q s≠0 := (sub_pos.mpr (hi e q)).ne'
  have hl : 1-J (C.left e q) q s≠0 := (sub_pos.mpr (hi _ q)).ne'
  have hr : 1-J (C.right e q) q s≠0 := (sub_pos.mpr (hi _ q)).ne'
  field_simp [hh.ne',he,hl,hr]
  exact Or.inl (by ring)
end
end JSP960.BookPrivateCavity

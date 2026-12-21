module

public import CriticalQueryActualLateNativeExactVetoTV
public import CriticalQueryActualLateNativeUniformPaddedSigned
@[expose] public section

/-! At a positive fraction of the critical width the missing veto has
a nonzero and explicitly computable TV cost; it is not a heuristic
triangle obstruction. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization Reference
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

theorem native_tv_plain_er_veto_calibration {k : ℕ} (P : FiniteLaw (Finset (Fin k×Fin k)))
    (q c : ℝ) (hq : 0<q) (h1 : q<1)
    (hP : EventTVBound P.mass (nativeERResidualOrdinalLaw k q hq h1).mass c) :
    |halfMassL1 P (nativeERPlainOrdinalLaw k q hq h1)-(1-(1-q^3)^k.choose 3)|≤
      c+(k.choose 3:ℝ)*(3*(k:ℝ))*(q^5+q^6) := by
  let Q := nativeERResidualOrdinalLaw k q hq h1
  let V := nativeERPlainOrdinalLaw k q hq h1
  let u := halfMassL1 P V
  let Z := eventProb (bitField (E:=Finset (Fin k)) q hq.le h1.le)
      (erTriangleFree (univ : Finset (Fin k)))
  have hCost : halfMassL1 P Q≤c := halfMassL1_le_of_EventTV _ _ _ hP
  have hQ : halfMassL1 Q V=1-Z := native_tf_to_plain_er_tv_exact k q hq h1
  have hSym : halfMassL1 Q P=halfMassL1 P Q := by
    unfold halfMassL1
    congr 1
    exact sum_congr rfl (fun _ _=>abs_sub_comm _ _)
  have hUp : u≤c+1-Z := by
    have h := halfMassL1_triangle P Q V
    change u≤_ at h
    linarith only [h,hCost,hQ]
  have hLo : 1-Z≤c+u := by
    have h := halfMassL1_triangle Q P V
    rw [hSym,hQ] at h
    change 1-Z≤halfMassL1 P Q+u at h
    linarith only [h,hCost]
  have hRef := er_triangle_free_product_approx (univ : Finset (Fin k)) q hq.le h1.le
  simp only [card_univ,Fintype.card_fin] at hRef
  change |Z-(1-q^3)^k.choose 3|≤_ at hRef
  have hE : |u-(1-Z)|≤c := abs_le.mpr ⟨by linarith only [hLo],by linarith only [hUp]⟩
  change |u-(1-(1-q^3)^k.choose 3)|≤_
  have hx : u-(1-(1-q^3)^k.choose 3)= (u-(1-Z))+((1-q^3)^k.choose 3-Z) := by ring
  rw [hx]
  refine (abs_add_le _ _).trans (add_le_add hE ?_)
  rw [abs_sub_comm]
  exact hRef

set_option maxHeartbeats 2200000 in
/-- Conditional on a good terminal host, the full labelled block versus
plain ER has TV distance given by the explicit missing-veto expression,
uniformly over the padded critical range, up to vanishing error. -/
theorem native_0795_uniform_padding_plain_er_veto_calibration (t ε : ℝ) (hε : 0<ε) :
    ∃ bad : (n : ℕ)→OriginalRank n→Bool,
      Tendsto (fun n=>prob (nativeRankSampleLaw n) (bad n)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,bad n z=false →
        ∀ (d : Fin n) (k : ℕ),k≤nativeNominalCriticalSize n t →
          let G := terminalSampleHost n z
          let q := nativeActualTerminalQ n z
          ∃ hk : k≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
            |halfMassL1 (nativeHostHoleLabelledLaw G univ k hk d) (nativeERPlainOrdinalLaw k q hq h1)
              -(1-(1-q^3)^k.choose 3)|≤ε+(k.choose 3:ℝ)*(3*(k:ℝ))*(q^5+q^6) := by
  obtain ⟨bad,hBad,hTV⟩ := native_0795_uniform_padded_critical_tv t ε hε
  refine ⟨bad,hBad,hTV.mono ?_⟩
  intro n h z hz d k hk G q
  obtain ⟨hk,hq,h1,hComp⟩ := h z hz d k hk
  rw [native_er_uniform_relabel_is_same_TF_law] at hComp
  exact ⟨hk,hq,h1,native_tv_plain_er_veto_calibration _ q ε hq h1 hComp⟩

#print axioms native_0795_uniform_padding_plain_er_veto_calibration
end
end JSP960.CriticalQuery.FixedSample


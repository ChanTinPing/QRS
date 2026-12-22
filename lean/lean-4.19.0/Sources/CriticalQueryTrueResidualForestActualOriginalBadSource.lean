module

public import CriticalQueryTrueResidualForestActualOriginalUniformDegree
public import CriticalQueryTrueResidualForestActualOriginalUniformSize
public import CriticalQueryTrueResidualForestActualOriginalWeightedTail
public import CriticalQueryTrueResidualForestActualNativeSupPower
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable FIFO JSP960.BookJointSurvival.Timeline
open scoped Topology Classical
noncomputable section

def forestOriginalBadSource {X : Type*} [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (V S : Finset X) (r M E σ : ℝ) (K : ℕ) : Prop :=
  forestHoleRowsBad G V S K (M/(V.card:ℝ)) E ∨
  ((residualClosedHole G V S).card:ℝ)<(V.card:ℝ)/8 ∨
  ∃ J⊆S,J.card≤K ∧
    let H := residualClosedHole G V (S\J)
    let A := forestActualMeanDegree H G
    r/32≤A ∧ r^2/8≤(H.card:ℝ) ∧
    ((r^(-93/100:ℝ)<∑ x∈H,1/(H.card:ℝ)*(((H.filter (G.Adj x)).card:ℝ)/A-1)^2) ∨
          ∃ x∈H, 64*(2*r^(53/100:ℝ)+9*σ)/r < |((H.filter (G.Adj x)).card:ℝ)/A-1|)

theorem forest_original_bad_source_decode {X : Type*} [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (V S : Finset X) (r M E σ : ℝ) (K : ℕ) (h : ¬forestOriginalBadSource G V S r M E σ K) :
    ¬forestHoleRowsBad G V S K (M/(V.card:ℝ)) E ∧
    (V.card:ℝ)/8≤(residualClosedHole G V S).card ∧
    (∀ J⊆S,J.card≤K → ∀ H : Finset X, H=residualClosedHole G V (S\J) →
      let A := forestActualMeanDegree H G
      r/32≤A → r^2/8≤(H.card:ℝ) →
      (∀ x∈H, |((H.filter (G.Adj x)).card:ℝ)/A-1|≤64*(2*r^(53/100:ℝ)+9*σ)/r) ∧
      (∑ x∈H,1/(H.card:ℝ)*(((H.filter (G.Adj x)).card:ℝ)/A-1)^2)≤r^(-93/100:ℝ)) := by
  refine ⟨fun h₁=>h (Or.inl h₁),le_of_not_gt (fun h₂=>h (Or.inr (Or.inl h₂))),?_⟩
  intro J hJS hJK H hEq
  subst H
  dsimp only
  intro hA hN
  refine ⟨fun x hx=>le_of_not_gt (fun hx' => h (Or.inr (Or.inr ⟨J,hJS,hJK,hA,hN,Or.inr ⟨x,hx,hx'⟩⟩))),
    le_of_not_gt (fun hr=>h (Or.inr (Or.inr ⟨J,hJS,hJK,hA,hN,Or.inl hr⟩)))⟩

theorem forest_indicator_union_three (A B C : Prop)
    [Decidable A] [Decidable B] [Decidable C] [Decidable (A∨B∨C)] :
    (if A∨B∨C then (1:ℝ) else 0)≤
      (if A then 1 else 0)+(if B then 1 else 0)+(if C then 1 else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> norm_num [hA,hB,hC]

set_option maxHeartbeats 1500000 in
/-- The edit-exterior budget pays all original-source bad gates at their
weighted natural scale, yet uses the true original uniform sample only
once. No tiny conditioning probability is divided out. -/
theorem native_forest_bad_original_source_tail (β ε : ℝ) (hβ : 0<β) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
    let r := √(n:ℝ)
    let G := terminalSampleHost n z
    let R := (univ : Finset (Fin n))
    let M := FixedRawHostWindow.mean G
    let σ := r^(1-β)
    (∀ x,|degreeReal G x-M|≤σ) →
    r/2≤M → M≤3*r/4 →
    nativeActualTerminalEnergy n z≤r^(301/100:ℝ) →
    ∀ (s Δ B K : ℕ) (E b₀ : ℝ), (s:ℝ)≤2*r → (Δ:ℝ)≤2*r →
      (B:ℝ)≤r^(1/200:ℝ) → (K:ℝ)≤r^(21/50:ℝ) →
      (∀ x,(R.filter (G.Adj x)).card≤Δ) →
      (∀ x y,y≠x → (R.filter (fun v=>G.Adj x v∧G.Adj y v)).card≤B) →
      sliceMean R s (fun S=>if forestHoleRowsBad G R S K (M/(n:ℝ)) E then (1:ℝ) else 0)≤b₀ →
      r*sliceMean R s (fun S=>if forestOriginalBadSource G R S r M E σ K then (1:ℝ) else 0)≤r*b₀+ε := by
  have hσ := eventual_const_rpow_absorption (c:=400) (a:=(1-β)/2) (b:=1/2) (by linarith only [hβ])
  have hSize := (native_sqrt_polynomial_exp_tail 1 (1/131072) 1 (by norm_num) (by norm_num)).eventually
    (eventually_le_nhds (show 0<ε/4 by positivity))
  have hDeg := (native_sqrt_polynomial_exp_tail 3 (1/32) (1/20) (by norm_num) (by norm_num)).eventually
    (eventually_le_nhds (show 0<ε/4 by positivity))
  filter_upwards [hσ,hSize,hDeg,native_original_all_omissions_degree_rows_uniform.{0},
    eventually_ge_atTop (400000000:ℕ)] with n hσ hSize hDeg hUniform hn
  intro z
  dsimp only
  intro hSup hML hMU hU s Δ B K E b₀ hs hΔ hB hK hDegree hCode hRows
  let r := √(n:ℝ)
  let G := terminalSampleHost n z
  let R := (univ : Finset (Fin n))
  let M := FixedRawHostWindow.mean G
  let U := nativeActualTerminalEnergy n z
  let σ := r^(1-β)
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hr0 : 0<r := Real.sqrt_pos.mpr hn0
  have hr20 : 20000≤r := by
    have h := Real.sqrt_le_sqrt (show (400000000:ℝ)≤n by exact_mod_cast hn)
    simpa only [r,show √(400000000:ℝ)=20000 by rw [show (400000000:ℝ)=20000^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ)≤20000)]] using h
  have hR2 : (R.card:ℝ)=r^2 := by
    unfold R r
    rw [Real.sq_sqrt hn0.le]
    simp only [card_univ,Fintype.card_fin]
  have hσ0 : 0≤σ := by unfold σ; positivity
  have hσ' : σ≤r/400 := by
    have h : 400*σ≤r := by unfold σ r; rw [native_sqrt_power_to_population,Real.sqrt_eq_rpow]; exact hσ
    linarith only [h]
  have hOld (x : Fin n) (_hx : x∈R) : |((R.filter (G.Adj x)).card:ℝ)-M|≤σ := hSup x
  have hNewSize := forest_uniform_original_size_tail G R s Δ r M σ hr20 hR2 hs hΔ
    (fun x _=>hDegree x) (by linarith only [hML,hr0]) hMU hσ0 hσ' hOld
  have hU0 : 0≤U := by unfold U nativeActualTerminalEnergy; positivity
  have hU' : (∑ x∈R,(((R.filter (G.Adj x)).card:ℝ)-M)^2)≤U := by
    change (∑ x : Fin n,(degreeReal G x-M)^2)≤(euclid (fun x=>degreeReal G x-M))^2
    unfold euclid
    rw [Real.sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)]
  have hNative := hUniform (Fin n) G R s Δ B K M U σ (by simp [R]) hs hΔ hB hK
    (by linarith only [hML,hr0]) (by linarith only [hMU,hr0]) hU0 hU
    (fun x _=>hDegree x) (fun x _ y _ h=>hCode x y h) hσ0 hOld hU'
  let f₀ := fun S=>if forestHoleRowsBad G R S K (M/(n:ℝ)) E then (1:ℝ) else 0
  let f₁ := fun S=>if ((residualClosedHole G R S).card:ℝ)<(R.card:ℝ)/8 then (1:ℝ) else 0
  let f₂ := fun S=>if ∃ J⊆S,J.card≤K ∧ let H := residualClosedHole G R (S\J)
      let A := forestActualMeanDegree H G
      r/32≤A ∧ r^2/8≤(H.card:ℝ) ∧
      ((r^(-93/100:ℝ)<∑ x∈H,1/(H.card:ℝ)*(((H.filter (G.Adj x)).card:ℝ)/A-1)^2) ∨
          ∃ x∈H, 64*(2*r^(53/100:ℝ)+9*σ)/r < |((H.filter (G.Adj x)).card:ℝ)/A-1|)
      then (1:ℝ) else 0
  have hSum := sliceMean_mono R s (fun S=>if forestOriginalBadSource G R S r M E σ K then (1:ℝ) else 0)
    (fun S=>f₀ S+f₁ S+f₂ S) (by
      intro S
      have hcard : (R.card:ℝ)=n := by simp [R]
      unfold f₀ f₁ f₂ forestOriginalBadSource
      rw [hcard]
      dsimp only
      split_ifs <;> norm_num
      rename_i hOR hA hB hC
      exact hOR.elim hA (fun h=>h.elim hB hC))
  rw [sliceMean_add,sliceMean_add] at hSum
  have hNative' : sliceMean R s f₂ ≤ (n:ℝ)*2*Real.exp (-r^(1/20:ℝ)/32) := by
    convert hNative using 1
    congr 1
    funext S
    unfold f₂ r
    split <;> rfl
  have ha := hSum.trans (add_le_add (add_le_add hRows hNewSize) hNative')
  have he1 : r*(2*Real.exp (-r/131072))≤ε/2 := by
    have h := hSize
    change r^((1:ℝ))*Real.exp (-(1/131072:ℝ)*r^((1:ℝ)))≤ε/4 at h
    rw [Real.rpow_one] at h
    rw [show -r/131072=-(1/131072:ℝ)*r by ring]
    linarith only [h]
  have he2 : r*((n:ℝ)*2*Real.exp (-r^(1/20:ℝ)/32))≤ε/2 := by
    have h := hDeg
    change r^(3:ℝ)*Real.exp (-(1/32:ℝ)*r^(1/20:ℝ))≤ε/4 at h
    rw [show r^(3:ℝ)=r^3 by norm_cast] at h
    rw [←Real.sq_sqrt hn0.le]
    change r*(r^2*2*Real.exp (-r^(1/20:ℝ)/32))≤ε/2
    rw [show -r^(1/20:ℝ)/32=-(1/32:ℝ)*r^(1/20:ℝ) by ring]
    nlinarith only [h]
  have he := mul_le_mul_of_nonneg_left ha hr0.le
  nlinarith only [he,he1,he2]

#print axioms native_forest_bad_original_source_tail
end
end JSP960.CriticalQuery.FixedSample




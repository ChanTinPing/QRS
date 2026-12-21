module

-- Unverified source: (18), from exact slot laws and physical local envelopes.
public import TrueFourCycleRawProxySignedRows
public import TrueFourCycleRawProxyGateSubtraction
public import TrueFourCycleRawProxyCumulativeClose
@[expose] public section

/-! This deterministic theorem does not require the effective signed
operator, a real pointwise survival-ratio estimate, or pointwise
smallness of the connected raw error. Its input is the precise
raw-to-proxy difference equation at the physical rows and the
pointwise *reference* box. -/
namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory intervalIntegral
open scoped Interval BigOperators
noncomputable section

theorem raw_proxy_nonlinear_terminal_comparison {I T : Type*}
    [Fintype I] [DecidableEq I] [Fintype T]
    (f : T→Fin 3→I) (l k : T→Equiv.Perm (Fin 3))
    (r z : ℝ→I→ℝ) (L M C A B E : ℝ→T→Fin 3→ℝ)
    (J : ℝ→T→Fin 3→ℝ) (w : ℝ→T→ℝ) (q : ℝ→ℝ)
    (hrc : ∀ a,Continuous (fun t=>r t a)) (hzc : ∀ a,Continuous (fun t=>z t a))
    (hLc : ∀ j i,Continuous (fun t=>L t j i)) (hMc : ∀ j i,Continuous (fun t=>M t j i))
    (hBc : ∀ j i,Continuous (fun t=>B t j i)) (hEc : ∀ j i,Continuous (fun t=>E t j i))
    (hqc : Continuous q) (h0 : r 0=z 0)
    {D b : ℝ} (hD : 0<D) (hb : b∈Icc (0:ℝ) 1)
    (hq : ∀ t∈Icc (0:ℝ) 1,q t∈Icc (0:ℝ) 1)
    (hr : ∀ t∈Icc (0:ℝ) 1,∀ a,0≤r t a)
    (hz : ∀ t∈Icc (0:ℝ) 1,∀ a,z t a∈Icc (0:ℝ) (2*q t))
    (hTruth : ∀ t∈Icc (0:ℝ) 1,∀ j i,L t j i∈Icc (0:ℝ) 1)
    (hShift : ∀ t∈Icc (0:ℝ) 1,∀ j i,r t (f j i)≤L t j i ∧ L t j i≤r t (f j i)+w t j)
    (hRef : ∀ t∈Icc (0:ℝ) 1,∀ j i,M t j i∈Icc (0:ℝ) (2*q t))
    (hW : ∀ t∈Icc (0:ℝ) 1,∀ j,w t j∈Icc (0:ℝ) 1)
    (hDrow : ∀ a,rawProxyWeightedRow f (fun _=>1) a≤2*D)
    (hWrow : ∀ t∈Icc (0:ℝ) 1,∀ a,rawProxyWeightedRow f (w t) a≤1)
    (hC₀ : ∀ t∈Icc (0:ℝ) 1,∀ j i,|C t j i|≤D⁻¹)
    (hC₁ : ∀ t∈Icc (0:ℝ) 1,∀ j i,|C t j i|≤3*(q t)^2)
    (hJ₀ : ∀ t∈Icc (0:ℝ) 1,∀ j i,J t j i≤1/2)
    (hJ₁ : ∀ t∈Icc (0:ℝ) 1,∀ j i,|J t j i|≤5*b)
    (hA : ∀ t∈Icc (0:ℝ) 1,∀ j i,|A t j i|≤B t j i)
    (hGate : ∀ t∈Icc (0:ℝ) 1,∀ j i,
      (1-J t j i)*(L t j i-r t (f j i)-(M t j i-z t (f j i))) =
        A t j i+J t j i*(r t (f j i)-z t (f j i))+
        L t j i*(∫ s in (0:ℝ)..t,
          L s j (k j i)*L s j (l j i)-M s j (k j i)*M s j (l j i)))
    (hEq : ∀ t∈Ioo (0:ℝ) 1,∀ a,HasDerivAt (fun s=>r s a-z s a)
      (rawProxySlotRow f (fun j i=>-(rawProxyTriple (L t) j-rawProxyTriple (M t) j+
        E t j i+C t j i*(L t j i-M t j i))) a) t) :
    let E₁ := fun t=>∑ j,∑ i,B t j i
    let E₀ := fun t=>∑ j,∑ i,|E t j i|
    (∑ a,|r 1 a-z 1 a|)≤180072*Real.exp (2000000*(D*rawProxyPrimitive (fun t=>q t^2) 1+1))*
      (rawProxyPrimitive E₁ 1+rawProxyPrimitive E₀ 1) := by
  intro E₁ E₀
  let δ (t : ℝ) (a : I) := r t a-z t a
  let Y (t : ℝ) (j : T) (i : Fin 3) := L t j i-r t (f j i)-(M t j i-z t (f j i))
  let X (t : ℝ) := ∑ a,|δ t a|
  let W (t : ℝ) := ∑ j,∑ i,|Y t j i|
  let V (u t : ℝ) := ∑ j,∑ i,w u j*|Y t j i|
  have hδc (a : I) : Continuous (fun t=>δ t a) := (hrc a).sub (hzc a)
  have hYc (j : T) (i : Fin 3) : Continuous (fun t=>Y t j i) :=
    ((hLc j i).sub (hrc (f j i))).sub ((hMc j i).sub (hzc (f j i)))
  have hXc : Continuous X := continuous_finset_sum _ (fun a _=>(hδc a).abs)
  have hE₁c : Continuous E₁ := continuous_finset_sum _ (fun j _=>continuous_finset_sum _ (fun i _=>hBc j i))
  have hE₀c : Continuous E₀ := continuous_finset_sum _ (fun j _=>continuous_finset_sum _ (fun i _=>(hEc j i).abs))
  have hWc : Continuous W := continuous_finset_sum _ (fun j _=>continuous_finset_sum _ (fun i _=>(hYc j i).abs))
  have hVc (u : ℝ) : Continuous (V u) := continuous_finset_sum _ (fun j _=>
    continuous_finset_sum _ (fun i _=>continuous_const.mul (hYc j i).abs))
  have hBn (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (j : T) (i : Fin 3) : 0≤B t j i :=
    (abs_nonneg _).trans (hA t ht j i)
  have hB (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0≤E₁ t :=
    Finset.sum_nonneg fun j _=>Finset.sum_nonneg fun i _=>hBn t ht j i
  have hHist (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (c : T→ℝ) (hc : ∀ j,c j∈Icc (0:ℝ) 1)
      (R : ℝ) (hR : ∀ a,rawProxyWeightedRow f c a≤R) :
    let Z (s : ℝ) := ∑ j,∑ i,c j*|Y s j i|
    Z t≤2*E₁ t+10*b*R*X t+6*(∫ s in (0:ℝ)..t,R*X s+Z s) := by
    intro Z
    have h := raw_proxy_local_gate_history f l k r z L M (J t) (A t) (B t)
      ht.1 hLc hMc hrc hzc
      (fun s hs=>hTruth s ⟨hs.1,hs.2.trans ht.2⟩)
      (fun s hs j i=>by
        have hs' : s∈Icc (0:ℝ) 1 := ⟨hs.1,hs.2.trans ht.2⟩
        have h := hRef s hs' j i
        exact ⟨h.1,h.2.trans (by linarith only [(hq s hs').2])⟩)
      (hJ₀ t ht) (hJ₁ t ht) (hA t ht) (hGate t ht)
    dsimp only at h
    have H := raw_proxy_weighted_history_fold f c hc l k hR
      (mul_nonneg (by norm_num : (0:ℝ)≤5) hb.1) ht.1 δ Y (B t) hδc hYc (hBn t ht)
      (by simpa only [show (2:ℝ)*(5*b)=10*b by ring] using h)
    dsimp only at H
    simpa only [E₁,X,Z,show (2:ℝ)*(5*b)=10*b by ring] using H
  have hAll (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      W t≤2*E₁ t+20*b*D*X t+6*(∫ s in (0:ℝ)..t,2*D*X s+W s) := by
    have h := hHist t ht (fun _=>1) (fun _=>⟨zero_le_one,le_rfl⟩) (2*D) hDrow
    dsimp only at h
    simpa only [one_mul,W,show (10:ℝ)*b*(2*D)=20*b*D by ring] using h
  have hFrozen (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (t : ℝ) (ht : t∈Icc (0:ℝ) u) :
      V u t≤2*E₁ t+10*b*X t+6*(∫ s in (0:ℝ)..t,X s+V u s) := by
    have h := hHist t ⟨ht.1,ht.2.trans hu.2⟩ (w u) (hW u hu) 1 (hWrow u hu)
    dsimp only at h
    simpa only [V,mul_one,one_mul] using h
  have hRoot (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
      ∃ d,HasDerivWithinAt X d (Ici t) t ∧
        d≤(8*D*q t^2+11)*X t+21*q t^2*W t+15*V t t+E₀ t := by
    have ht' := Ioo_subset_Icc_self ht
    exact raw_proxy_physical_l1_right_drift f r z (L t) (M t) (C t) (E t) (w t)
      hD (hq t ht') (hr t ht') (hz t ht') (hShift t ht') (hRef t ht')
      (hW t ht') hDrow (hWrow t ht') (hC₀ t ht') (hC₁ t ht') (hEq t ht)
  exact raw_proxy_cumulative_close X E₁ E₀ q W V hXc hE₁c hE₀c hqc hWc hVc
    (by simp [X,δ,h0]) (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _)) hB
    (fun _ _=>Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _)))
    hq hD.le hb hAll hFrozen hRoot

#print axioms raw_proxy_nonlinear_terminal_comparison
end
end JSP960.TrueFourCycle

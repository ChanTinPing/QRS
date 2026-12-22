module

public import TerminalDegreeLateEnergyThinSameMNoiseCenter
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.GlobalRankLaw
open scoped BigOperators Topology Classical
noncomputable section
open JSP960.BookJointSurvival JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CriticalQuery.FixedSample

theorem physical_rank_carrier_c4_mask (W : Type*) [Fintype W] [DecidableEq W]
    (r : ActualRank (physicalCompleteOffers (Fintype.card W+2))) :
    let n := Fintype.card W+2
    let A := terminalEdgeMask (c4PhaseHost n
      (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r))
    (physicalStaticRankCarrier W r).1 = fun u v=>A (staticCarrierRelabel W u) (staticCarrierRelabel W v) := by
  classical
  intro n M
  let g := actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r
  let e := staticCarrierRelabel W
  let A := terminalEdgeMask (c4PhaseHost n g)
  have hCanon (k : Edge) (hk : k∈g) : k.1<k.2 := (physicalRankTerminal_labels n r hk).1
  have hAdj (u v : Fin n) : A u v=decide (edge u.val v.val∈g) := by
    unfold A terminalEdgeMask c4PhaseHost
    rw [Bool.decide_congr (Finset.mem_filter)]
    have h := show (c4PhaseSite n g (Sym2.mk u v)=true) ↔ edge u.val v.val∈g from by
      simp only [c4PhaseSite,Sym2.lift_mk]
      refine (Iff.of_eq (@decide_eq_true_eq (adjacent g u.val v.val) _)).trans ?_
      unfold adjacent
      rcases le_total u.val v.val with h|h
      · rw [show edge u.val v.val=(u.val,v.val) by change (min _ _,max _ _)=_; rw [min_eq_left h,max_eq_right h]]
        exact ⟨fun hh=>hh.elim id (fun hh=>False.elim (by have H:=hCanon _ hh; dsimp at H; omega)),Or.inl⟩
      · rw [show edge u.val v.val=(v.val,u.val) by change (min _ _,max _ _)=_; rw [min_eq_right h,max_eq_left h]]
        exact ⟨fun hh=>hh.elim (fun hh=>False.elim (by have H:=hCanon _ hh; dsimp at H; omega)) id,Or.inr⟩
    have hMem : Sym2.mk u v ∈ @Finset.univ _ (c4Sym2Fintype n) := @Finset.mem_univ _ (c4Sym2Fintype n) _
    exact Bool.decide_congr ((and_iff_right hMem).trans h)
  have hGraph : (physicalStaticRankCarrier W r).1=(fun u v=>A (e u) (e v)) := by
    funext u v
    change decide (edge (e u).val (e v).val∈g)=A (e u) (e v)
    exact (hAdj (e u) (e v)).symm
  exact hGraph

theorem degree_gate_centeredC4Capacity_bound {W : Type*} [Fintype W] [DecidableEq W]
    (A : W→W→Bool) (hW : 6≤Fintype.card W)
    (hRows : ∀ u, (7/10:ℝ)*Real.sqrt (Fintype.card W:ℝ)≤observedDegree A u ∧
      observedDegree A u≤(143/200:ℝ)*Real.sqrt (Fintype.card W:ℝ)) :
    let n := (Fintype.card W:ℝ)
    0≤observedDensity A ∧ observedDensity A≤2*n^(-1/2:ℝ) ∧
      n^(3/2:ℝ)/4096≤centeredC4Capacity A := by
  intro n
  have hn6 : 6≤n := by dsimp [n]; exact_mod_cast hW
  have hn : 0<n := by linarith
  let d := Real.sqrt n
  have hd0 : 0<d := Real.sqrt_pos.mpr hn
  have hd : d^2=n := Real.sq_sqrt hn.le
  have hD := native_observed_degree_mean_eq A (by omega)
  change (n-1)*observedDensity A = _/n at hD
  have hLow := Finset.sum_le_sum (fun x (_ : x∈Finset.univ)=> (hRows x).1)
  have hHi := Finset.sum_le_sum (fun x (_ : x∈Finset.univ)=> (hRows x).2)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hLow hHi
  have hl : (7/10:ℝ)*d≤(n-1)*observedDensity A := by
    rw [hD]; exact (le_div_iff₀ hn).mpr (by simpa [n,d,mul_comm,mul_left_comm,mul_assoc] using hLow)
  have hu : (n-1)*observedDensity A≤(143/200:ℝ)*d := by
    rw [hD]; exact (div_le_iff₀ hn).mpr (by simpa [n,d,mul_comm,mul_left_comm,mul_assoc] using hHi)
  have hp0 : 0≤observedDensity A := by
    have hmul : 0≤(n-1)*observedDensity A := (mul_nonneg (by norm_num) hd0.le).trans hl
    exact nonneg_of_mul_nonneg_right hmul (by linarith only [hn6])
  have hp : observedDensity A≤2*n^(-1/2:ℝ) := by
    rw [show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg hn.le,←Real.sqrt_eq_rpow]
    change observedDensity A≤2*d⁻¹
    have hh : 0≤(n-1-n/2)*observedDensity A := mul_nonneg (by linarith) hp0
    have hu2 : n/2*observedDensity A≤d := by linarith only [hh,hu,hd0]
    rw [←hd,pow_two] at hu2
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ hd0).mpr
    apply le_of_mul_le_mul_right _ hd0
    nlinarith only [hu2]
  have hC := degree_gate_C4_bridge_scale_lower A hW (by linarith only [hl,hd0]) hp0
  unfold physicalC4BridgeScale at hC
  change d^5/1024≤4*(n-3)*centeredC4Capacity A at hC
  have hCap : 0≤centeredC4Capacity A := by
    change 0≤n*(n-1)*(n-2)*(n-3)*(observedDensity A)^5/8
    have hn1 : 0≤n-1 := by linarith
    have hn2 : 0≤n-2 := by linarith
    have hn3 : 0≤n-3 := by linarith
    positivity
  have hPow : n^(3/2:ℝ)=d^3 := by
    unfold d
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hn.le]
    norm_num
  refine ⟨hp0,hp,?_⟩
  rw [hPow]
  have hBig := hC.trans (mul_le_mul_of_nonneg_right (show 4*(n-3)≤4*n by linarith) hCap)
  rw [←hd] at hBig
  apply le_of_mul_le_mul_right _ (pow_pos hd0 2)
  nlinarith only [hBig]

#print axioms degree_gate_centeredC4Capacity_bound
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

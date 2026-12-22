module

public import CriticalQueryActualStencilWholeProduct
@[expose] public section

/-! The three actual reduced-stencil factors are now explicit:
a uniform root factor, a pinned one-edge factor, and an unpinned
spectrally mixed suffix. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def literalRootFactor (F : AbstractOrdinalFIFO) (b : ℕ) (x : V) : LiteralConnectorSpec F V where
  steps := 0
  chain := ⟨fun _=>b,fun i j h=>False.elim (not_lt_of_ge (Fin.eq_zero j ▸ Fin.zero_le i) h),
    fun i=>i.elim0⟩
  target := x
  pin := none
  rootStart := true
  cost := 2/(Fintype.card V:ℝ)

theorem literal_root_factor_ok (P : V→FiniteLaw V) (F : AbstractOrdinalFIFO)
    (b : ℕ) (x : V) (hP : F.parent b=none) :
    LiteralConnectorGood P (literalRootFactor F b x) := by
  let : Nonempty V := ⟨x⟩
  have hN : (0:ℝ)<Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨div_pos (by norm_num) hN,?_,fun _=>hP,fun _=>rfl,fun _=>le_rfl⟩
  intro hf
  cases hf

def literalOneEdgeChain (F : AbstractOrdinalFIFO) (b a : ℕ) (hAB : a<b)
    (hP : F.parent b=some a) : OrdinalAncestryChain F 1 where
  vertex := fun j=>if j.val=0 then a else b
  strictly := by
    intro i j h
    have hi : i.val=0 := by have hi:=i.isLt; have hj:=j.isLt; change i.val<j.val at h; omega
    have hj : j.val≠0 := by change i.val<j.val at h; omega
    simp only [hi,hj,ite_true,ite_false]
    exact hAB
  parent := by
    intro j
    have hj : j=0 := Fin.eq_zero j
    subst j
    exact hP

def literalPinnedEdgeFactor (P : V→FiniteLaw V) (F : AbstractOrdinalFIFO)
    (b a : ℕ) (hAB : a<b) (hP : F.parent b=some a) (x y : V) (err : ℝ) : LiteralConnectorSpec F V where
  steps := 1
  chain := literalOneEdgeChain F b a hAB hP
  target := y
  pin := some x
  rootStart := false
  cost := 2*(P x).mass y+err

theorem literal_pinned_edge_factor_ok (P : V→FiniteLaw V) (F : AbstractOrdinalFIFO)
    (b a : ℕ) (hAB : a<b) (hP : F.parent b=some a) (x y : V) (err : ℝ) (he : 0<err) :
    LiteralConnectorGood P (literalPinnedEdgeFactor P F b a hAB hP x y err) := by
  refine ⟨by dsimp [literalPinnedEdgeFactor]; linarith only [he,(P x).nonneg y],?_,?_,?_,?_⟩
  · intro _ u hu
    change u=x at hu
    subst u
    have hReach : targetReach P y 1 x=(P x).mass y := by
      simp only [targetReach,pathMean,mul_ite,mul_one,mul_zero,←sum_filter,filter_eq',mem_univ,ite_true,sum_singleton]
    simp only [literalPinnedEdgeFactor,pow_one,hReach]
    linarith only [he]
  all_goals intro h; cases h

omit [DecidableEq V] in
def literalMixedSuffixFactor {F : AbstractOrdinalFIFO} {s : ℕ}
    (c : OrdinalAncestryChain F s) (z : V) : LiteralConnectorSpec F V where
  steps := s
  chain := c
  target := z
  pin := none
  rootStart := false
  cost := (2:ℝ)^s*(4/(Fintype.card V:ℝ))

theorem literal_mixed_suffix_factor_ok (G : SimpleGraph V) [DecidableRel G.Adj]
    (Wh : FixedRawHostWindow G) {F : AbstractOrdinalFIFO} {s : ℕ}
    (c : OrdinalAncestryChain F s) (z : V)
    (hs : (FixedRawHostWindow.ω G Wh)^s*(2*(Fintype.card V:ℝ))≤1) :
    LiteralConnectorGood (ordinaryNeighborLaw G Wh.nonemptyRow) (literalMixedSuffixFactor c z) := by
  let : Nonempty V := ⟨z⟩
  let N := (Fintype.card V:ℝ)
  let D := FixedRawHostWindow.mean G
  have hn : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  have hD : 0<D := Wh.mean_pos
  refine ⟨mul_pos (pow_pos (by norm_num) _) (div_pos (by norm_num) hn),?_,?_,?_,?_⟩
  · intro _ x _
    have hAvg : (∑ x,degreeReal G x)=N*D := by
      change (∑ x,degreeReal G x)=(Fintype.card V:ℝ)*forestActualMeanDegree (univ : Finset V) G
      simpa only [card_univ,degreeReal_eq_forest_univ_degree] using
        forest_actual_mean_degree_eq (univ : Finset V) G (by simpa only [card_univ] using hn)
    let π := forestHostStationary univ (forestAdjMatrix G) z
    have hπ : π=degreeReal G z/(N*D) := by
      unfold π forestHostStationary
      simp only [degreeReal_eq_forest_univ_degree,hAvg]
    have hp0 : 0<π := by
      rw [hπ]
      exact div_pos ((half_pos hD).trans_le (Wh.mean_min z)) (mul_pos hn hD)
    have hp2 : π≤2/N := by
      rw [hπ,div_le_div_iff₀ (mul_pos hn hD) hn]
      have hh := mul_le_mul_of_nonneg_right (Wh.mean_max z) hn.le
      change degreeReal G z*N≤2*D*N at hh
      linarith only [hh]
    have H := (actual_host_rw_endpoint_mix G Wh.nonemptyRow Wh.spectral Wh.spectral_nonneg Wh.mean_pos
      Wh.mean_min Wh.spectral_bound s x z).trans hs
    have hm : targetReach (ordinaryNeighborLaw G Wh.nonemptyRow) z s x≤2*π := by
      apply (div_le_iff₀ hp0).mp
      have hp := (abs_le.mp H).2
      change targetReach (ordinaryNeighborLaw G Wh.nonemptyRow) z s x/π-1≤1 at hp
      linarith only [hp]
    change (2:ℝ)^s*targetReach (ordinaryNeighborLaw G Wh.nonemptyRow) z s x≤(2:ℝ)^s*(4/N)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hm.trans ((mul_le_mul_of_nonneg_left hp2 (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))
  all_goals intro h; cases h

#print axioms literal_mixed_suffix_factor_ok
#print axioms literal_pinned_edge_factor_ok
end
end JSP960.CriticalQuery.FixedSample

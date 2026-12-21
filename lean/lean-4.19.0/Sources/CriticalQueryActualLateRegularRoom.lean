module

public import CriticalQueryActualLatePhysicalInvariant
public import CriticalQueryActualLateCountDriftBounds
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_late_row_regular_and_pool
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (hW : Wh.Δ≤W+2)
    (D a : ℝ) (hN : 1<(Fintype.card V:ℝ)) (hD : 0<D) (hA : 0<a)
    (hRD : a≤(Wh.r:ℝ)*D/(8*(Fintype.card V:ℝ)))
    (hDeg : ∀ x,D/2≤degreeReal G x)
    (hFresh : ((Wh.K*Wh.B+Wh.K:ℕ):ℝ)≤D/4)
    (hQuota : 2*(Wh.K*(Wh.cap+1))≤Wh.r)
    (hHalf : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (h : List (IntegerAction W×OrderedArrival W V))
    (hi : literalLatePhysicalInvariant G Wh T W d h) (hK : h.length<Wh.K)
    (x : V) (xs : List V) (hNow : (orderedFineCursor G T W h).state.queue.current=x::xs) :
    let S := orderedFineCursor G T W h
    let m := (hostHits G x S.state.unseen).card
    let k := S.quota
    let N := S.state.unseen.card
    let n := Fintype.card V
    physicalCountRegular m k N k W (D/((n:ℝ)-1)) a ∧
       (k:ℝ)/(N:ℝ)≤2*(Wh.r:ℝ)/(n:ℝ) ∧ (n:ℝ)/2≤(N:ℝ) ∧
       (D/4≤(m:ℝ)) ∧ (m≤Wh.Δ) ∧ (k≤Wh.r) := by
  let S := orderedFineCursor G T W h
  let m := (hostHits G x S.state.unseen).card
  let k := S.quota
  let N := S.state.unseen.card
  let n := Fintype.card V
  have hk : k≤Wh.r := hi.1.quotaUpper
  have hh := unseen_card_cap G (univ : Finset V) S.state.processed S.state.roots Wh.Δ
      (fun y _=>Wh.degrees y)
  rw [←hi.1.unseen,card_univ] at hh
  have hL₀ : S.state.processed.card≤Wh.K := hi.1.proc.trans hK.le
  have hR₀ : S.state.roots.card≤Wh.K := hi.1.roots.trans hK.le
  have hVol : n≤N+(Wh.K*Wh.Δ+Wh.K) := by
    change n≤N+(S.state.processed.card*Wh.Δ+S.state.roots.card) at hh
    have hmul := Nat.mul_le_mul_right Wh.Δ hL₀
    omega
  have hHost := Wh.hostSize
  have hTop : Wh.r+Wh.Δ≤N := by omega
  have hHalfN : 2*N≥n := by omega
  have hnr : (n:ℝ)/2≤(N:ℝ) := by
    have HH : (n:ℝ)≤2*(N:ℝ) := by exact_mod_cast hHalfN
    linarith
  have hN' : 0<(N:ℝ) := by linarith
  have hΔ : 0<Wh.Δ := (card_pos.mpr (Wh.nonemptyRow x)).trans_le (Wh.degrees x)
  have hhn : N≤n := by
    change S.state.unseen.card≤Fintype.card V
    rw [←card_univ]
    exact card_le_card (subset_univ _)
  have hm : m≤Wh.Δ :=
    (card_le_card (filter_subset_filter _ (subset_univ _) : hostHits G x S.state.unseen⊆neighbors G x)).trans (Wh.degrees x)
  have hNow' : S.state.queue.current=x::xs := hNow
  have hxA : x∈oldActive S.state := by simp [oldActive,active,hNow']
  have hx : x∉S.state.processed := fun he=>disjoint_left.mp hi.1.live.2.2.2.1 hxA he
  have hDebt := deterministic_full_host_fresh_debt G S.state.processed S.state.roots x hx Wh.B Wh.codegrees
  rw [←hi.1.unseen] at hDebt
  change (neighbors G x).card≤m+S.state.processed.card*Wh.B+S.state.roots.card at hDebt
  have hD' : (neighbors G x).card≤m+(Wh.K*Wh.B+Wh.K) := by
    have hmul := Nat.mul_le_mul_right Wh.B hL₀
    omega
  have hmLo : D/4≤(m:ℝ) := by
    have h := hDeg x
    change D/2≤((neighbors G x).card:ℝ) at h
    have hd₀ : ((neighbors G x).card:ℝ)≤(m:ℝ)+((Wh.K*Wh.B+Wh.K:ℕ):ℝ) := by
      exact_mod_cast hD'
    linarith only [h,hd₀,hFresh]
  have hkLo : Wh.r≤2*k := by
    have HQ := hi.1.quotaLower
    change Wh.r≤k+h.length*(Wh.cap+1) at HQ
    have hs := Nat.mul_le_mul_right (Wh.cap+1) hK.le
    omega
  have hkLo' : (Wh.r:ℝ)/2≤(k:ℝ) := by
    have H : (Wh.r:ℝ)≤2*(k:ℝ) := by exact_mod_cast hkLo
    linarith
  have hratio : (Wh.r:ℝ)/(2*(n:ℝ))≤(k:ℝ)/(N:ℝ) := by
    rw [div_le_div_iff₀ (by positivity : 0<2*(n:ℝ)) hN']
    have hnn : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hhn
    have hh₁ := mul_le_mul_of_nonneg_left hnn (Nat.cast_nonneg (α:=ℝ) Wh.r)
    have hh₂ := mul_le_mul_of_nonneg_right (show (Wh.r:ℝ)≤2*(k:ℝ) by linarith) (by positivity : 0≤(n:ℝ))
    nlinarith only [hh₁,hh₂]
  have ha₁ : a≤(m:ℝ)*((k:ℝ)/(N:ℝ)) := by
    apply hRD.trans
    calc
      _ = D/4*((Wh.r:ℝ)/(2*(n:ℝ))) := by ring
      _ ≤ _ := mul_le_mul hmLo hratio (by positivity) (Nat.cast_nonneg _)
  have hp₀ : 0≤D/((n:ℝ)-1) := div_nonneg hD.le (by linarith)
  have hp₁ : D/(4*(n:ℝ))≤D/((n:ℝ)-1) := by
    apply div_le_div_of_nonneg_left hD.le (by linarith)
    linarith
  have ha₂ : a≤(k:ℝ)*(D/((n:ℝ)-1)) := by
    exact hRD.trans ((show (Wh.r:ℝ)*D/(8*(n:ℝ))=(Wh.r:ℝ)/2*(D/(4*(n:ℝ))) by ring).le.trans
      (mul_le_mul hkLo' hp₁ (by positivity) (Nat.cast_nonneg _)))
  have hkPos : 0<k := by
    have hM : 0 < (m:ℝ)*((k:ℝ)/(N:ℝ)) := hA.trans_le ha₁
    by_contra hk'
    have hzero : k=0 := by omega
    rw [hzero,Nat.cast_zero,zero_div,mul_zero] at hM
    exact (lt_irrefl _ hM)
  change physicalCountRegular m k N k W (D/((n:ℝ)-1)) a ∧
      (k:ℝ)/(N:ℝ)≤2*(Wh.r:ℝ)/(n:ℝ) ∧ (n:ℝ)/2≤(N:ℝ) ∧
       (D/4≤(m:ℝ)) ∧ (m≤Wh.Δ) ∧ (k≤Wh.r)
  refine ⟨⟨(show m<N by omega),hkPos,(show k<N by omega),hm.trans hW,ha₁,ha₂⟩,?_,hnr,hmLo,hm,hk⟩
  rw [div_le_div_iff₀ hN' (by positivity : 0<(n:ℝ))]
  have h₁ := mul_le_mul_of_nonneg_right (show (k:ℝ)≤(Wh.r:ℝ) by exact_mod_cast hk)
    (Nat.cast_nonneg (α:=ℝ) n)
  have h₂ := mul_le_mul_of_nonneg_left (show (n:ℝ)≤2*(N:ℝ) by linarith) (Nat.cast_nonneg (α:=ℝ) Wh.r)
  nlinarith only [h₁,h₂]

#print axioms actual_late_row_regular_and_pool
end
end JSP960.CriticalQuery.FixedSample

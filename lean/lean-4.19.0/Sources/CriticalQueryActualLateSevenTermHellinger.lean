module

public import CriticalQueryActualLateRegularRoom
public import CriticalQueryActualAdaptiveMeanSquare
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def literalLateRowSquareDebt (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℝ) (C : CanonicalCursor V) : ℝ :=
  let n : ℝ := Fintype.card V
  let p := D/(n-1)
  match C.state.queue.current with
  | [] => 0
  | x::_ =>
    let j : ℝ := C.state.processed.card
    let pair := (∑ y∈C.state.processed,codegreeOff G y x)-j*(D^2/n)
    let seen := n-(C.state.unseen.card:ℝ)-D*j
    let old : ℝ := TrueChronology.oldHistoryLoss G univ C.state.processed x
    let root : ℝ := physicalForcedNeighborLoss G C.state.processed C.state.roots x
    (degreeReal G x-D)^2+p^2+pair^2+old^2+root^2+(j*(p*D-D^2/n))^2+(p*seen)^2

def literalLateRowDeterministicBase (n D r Δ C t : ℝ) : ℝ :=
  let p := D/(n-1)
  let Q := 2*r/n
  2*(16*(4*Δ/n)+8*Δ*Q^2+2*r*p^2)+4*Real.exp (r*p*(Real.exp t-1)-t*C)

theorem literal_late_actual_hsq_from_seven_term_row
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (hW : Wh.Δ≤W+2)
    (D a t : ℝ) (hN : 1<(Fintype.card V:ℝ)) (hD : 0<D) (hA : 0<a) (ht : 0≤t)
    (hp : 0<D/((Fintype.card V:ℝ)-1)) (hp1 : D/((Fintype.card V:ℝ)-1)<1)
    (hRD : a≤(Wh.r:ℝ)*D/(8*(Fintype.card V:ℝ))) (hDeg : ∀ x,D/2≤degreeReal G x)
    (hFresh : ((Wh.K*Wh.B+Wh.K:ℕ):ℝ)≤D/4)
    (hQuota : 2*(Wh.K*(Wh.cap+1))≤Wh.r)
    (hHalf : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V) (hQuarter : 4*Wh.Δ≤Fintype.card V)
    (h : List (IntegerAction W×OrderedArrival W V))
    (hi : literalLatePhysicalInvariant G Wh T W d h) (hK : h.length<Wh.K) :
    let n : ℝ := Fintype.card V
    let p := D/(n-1)
    let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
      cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
    hsq (orderedTrueKernel G T W h) (orderedLiftKernel G T W L h)≤
      literalLateRowDeterministicBase n D Wh.r Wh.Δ Wh.cap t+
        ((14*(2*(Wh.r:ℝ)/n)^2)/a)*literalLateRowSquareDebt G D (orderedFineCursor G T W h) := by
  let n : ℝ := Fintype.card V
  let p := D/(n-1)
  let Q := 2*(Wh.r:ℝ)/n
  let S := orderedFineCursor G T W h
  have hReg (x : V) (xs : List V) (hx : S.state.queue.current=x::xs) :=
    actual_late_row_regular_and_pool G Wh T W d hW D a hN hD hA hRD hDeg hFresh hQuota hHalf h hi hK x xs hx
  have H := actual_aligned_capped_reference_row_hsq G T W Wh.r Wh.cap d p a t hp hp1 hA ht h
    hi.1 hi.2.1 (fun x xs hx=>(hReg x xs hx).1)
  dsimp only at H ⊢
  cases hS : S.state.queue.current with
  | nil =>
    have hh : (orderedFineCursor G T W h).state.queue.current=[] := hS
    simp only [hh] at H
    apply H.trans
    simp only [literalLateRowSquareDebt,hh,mul_zero,add_zero,literalLateRowDeterministicBase]
    positivity
  | cons x xs =>
    obtain ⟨_,hQ,hVol,_,hm,hk⟩:=hReg x xs hS
    let m : ℝ := (hostHits G x S.state.unseen).card
    let N : ℝ := S.state.unseen.card
    let k : ℝ := S.quota
    have hh : (orderedFineCursor G T W h).state.queue.current=x::xs := hS
    change k/N≤Q at hQ
    change n/2≤N at hVol
    have hmr : m≤(Wh.Δ:ℝ) := by
      change ((hostHits G x (orderedFineCursor G T W h).state.unseen).card:ℝ)≤(Wh.Δ:ℝ)
      exact_mod_cast hm
    have hkr : k≤(Wh.r:ℝ) := by
      change ((orderedFineCursor G T W h).quota:ℝ)≤(Wh.r:ℝ)
      exact_mod_cast hk
    have hM4 : 4*(Wh.Δ:ℝ)≤n := by
      change 4*(Wh.Δ:ℝ)≤(Fintype.card V:ℝ)
      exact_mod_cast hQuarter
    have hN0 : 0<N := by linarith
    have hDiff : n/4≤N-m := by linarith
    have hmpos : 0≤m := by dsimp [m]; positivity
    have hkpos : 0≤k := by dsimp [k]; positivity
    have hFrac : m/(N-m)≤4*(Wh.Δ:ℝ)/n := by
      rw [div_le_div_iff₀ (by linarith : 0<N-m) (by linarith : 0<n)]
      have h1:=mul_le_mul_of_nonneg_right hmr (show 0≤n by linarith)
      have h2:=mul_le_mul_of_nonneg_left hDiff (by positivity : 0≤4*(Wh.Δ:ℝ))
      nlinarith only [h1,h2]
    have hQ2 : (k/N)^2≤Q^2 := pow_le_pow_left₀ (div_nonneg hkpos hN0.le) hQ _
    have hPexp : Real.exp (k*p*(Real.exp t-1)-t*Wh.cap)≤
        Real.exp ((Wh.r:ℝ)*p*(Real.exp t-1)-t*Wh.cap) := by
      apply Real.exp_le_exp.mpr
      have he : 0≤Real.exp t-1 := sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr ht)
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkr hp.le) he) _
    have hMean := actual_adaptive_reference_mean_square G T W Wh.r Wh.cap d h hi.1 x xs hh D Q hN hN0 hQ
    have hDsq : literalLateRowSquareDebt G D S≥0 := by
      unfold literalLateRowSquareDebt
      simp only [hS]
      positivity
    have hMean' : (m*(k/N)-k*p)^2≤Q^2*7*(literalLateRowSquareDebt G D S) := by
      simpa only [literalLateRowSquareDebt,hS] using hMean
    simp only [hh] at H
    change _≤2*(16*(m/(N-m))+8*m*(k/N)^2+2*k*p^2+(m*(k/N)-k*p)^2/a)+
      4*Real.exp (k*p*(Real.exp t-1)-t*Wh.cap) at H
    change _≤literalLateRowDeterministicBase n D Wh.r Wh.Δ Wh.cap t+
      (14*Q^2/a)*literalLateRowSquareDebt G D S
    apply H.trans
    have hProd := mul_le_mul hmr hQ2 (sq_nonneg _) (Nat.cast_nonneg _)
    have hP := mul_le_mul_of_nonneg_right hkr (sq_nonneg p)
    have hErr := div_le_div_of_nonneg_right hMean' hA.le
    unfold literalLateRowDeterministicBase
    change _≤2*(16*(4*(Wh.Δ:ℝ)/n)+8*(Wh.Δ:ℝ)*Q^2+2*(Wh.r:ℝ)*p^2)+
      4*Real.exp ((Wh.r:ℝ)*p*(Real.exp t-1)-t*Wh.cap)+(14*Q^2/a)*literalLateRowSquareDebt G D S
    have hEq : 2*(Q^2*7*literalLateRowSquareDebt G D S/a) =
        (14*Q^2/a)*literalLateRowSquareDebt G D S := by ring
    linarith only [hFrac,hProd,hP,hPexp,hErr,hEq]

#print axioms literal_late_actual_hsq_from_seven_term_row
end
end JSP960.CriticalQuery.FixedSample

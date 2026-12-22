module

public import BookPrivateCavitySameMReservoirAnalyticScales
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Classical Filter
open scoped Topology BigOperators

structure FixedParityKernel {V K : Type*} [Fintype V] [DecidableEq V]
    (L : Finset (Sym2 V)) (A : Finset K) (C : K→Finset (Sym2 V)) (t : ℕ) (p : Finset V) : Prop where
  room : 10≤Fintype.card V
  endpoint : ∀ e∈L,physicalU e≠physicalV e
  even : p.card%2=0
  adm : Admissible (3*fixedMaskK (Fintype.card V)) L A C
  single : ∀ e∈L,Compatible A C {e}
  cross : ∀ S : Finset V,(fixedMaskQ (Fintype.card V)*Fintype.card V/40)*
      ((min S.card (Fintype.card V-S.card):ℕ):ℝ) ≤ ((crossingSet L physicalU physicalV S).card:ℝ)
  noncross : ∀ S : Finset V,(fixedMaskQ (Fintype.card V))^2*(Fintype.card V:ℝ)^2/320≤
    ((L\crossingSet L physicalU physicalV S).card:ℝ)
  volLow : (29/100:ℝ)*fixedMaskQ (Fintype.card V)*(Fintype.card V:ℝ)^2≤L.card
  volHigh : (L.card:ℝ)≤2*fixedMaskQ (Fintype.card V)*(Fintype.card V:ℝ)^2
  volSquare : (L.card:ℝ)≤(Fintype.card V:ℝ)^2
  tLow : (33/100:ℝ)*fixedMaskQ (Fintype.card V)*(Fintype.card V:ℝ)^(3/2:ℝ)≤t
  tHigh : (t:ℝ)≤(37/100:ℝ)*fixedMaskQ (Fintype.card V)*(Fintype.card V:ℝ)^(3/2:ℝ)

set_option maxHeartbeats 1500000 in
theorem fixed_parity_kernel_eventual
    {V K : ℕ→Type*} [∀n,Fintype (V n)] [∀n,DecidableEq (V n)] [∀n,DecidableEq (K n)]
    (L : ∀n,Finset (Sym2 (V n))) (A : ∀n,Finset (K n)) (C : ∀n,K n→Finset (Sym2 (V n)))
    (t : ℕ→ℕ) (p : ∀n,Finset (V n))
    (hInf : Tendsto (fun n => (Fintype.card (V n):ℝ)) atTop atTop)
    (hReady : ∀ᶠ n in atTop,FixedParityKernel (L n) (A n) (C n) (t n) (p n)) :
    ∀ᶠ n in atTop,
      let c := (3/2:ℝ)/(Fintype.card (V n→Bool))
      let T := ((exactRoster (L n) (A n) (C n) (t n)).card:ℝ)
      let P := ((exactParityRoster (L n) (A n) (C n) (t n) outsideEndpoints (p n)).card:ℝ)
      c*T≤P ∧ P≤2*c*T := by
  have ho := hInf.eventually physical_analytic_eventual
  obtain ⟨k,hCut⟩ := eventually_atTop.mp (hReady.and ho)
  let j (n : ℕ) := n+k
  let N (n : ℕ) := (Fintype.card (V (j n)):ℝ)
  let Δ (n : ℕ) := 3*fixedMaskK (N n)
  let B (n : ℕ) := fixedMaskQ (N n)*(N n)/40
  let D (n : ℕ) := (fixedMaskQ (N n))^2*(N n)^2/320
  have hK (n : ℕ) := (hCut (j n) (by dsimp [j]; omega)).1
  have hN (n : ℕ) := (hCut (j n) (by dsimp [j]; omega)).2
  have hΔ (n : ℕ) : (Δ n:ℝ)≤6*(N n)^(1/4:ℝ) := fixedK_linear_bound _ (hN n).1
  have hs (n : ℕ) := physical_saddle_ready (L (j n)) (A (j n)) (C (j n)) (t (j n)) (Δ n) (N n)
      (hN n) (hΔ n) (hK n).adm (hK n).single (hK n).volLow (hK n).volHigh (hK n).tLow (hK n).tHigh
  have hAexists (n : ℕ) := (hs n).2.2
  choose a hMean hLo hHi using hAexists
  have ha (n : ℕ) : 0<a n :=
    (show 0<(1/16:ℝ)*(N n)^(-1/2:ℝ) from mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (show 0<N n by linarith [(hN n).1]) _)).trans_le (hLo n)
  have hAnalytic (n : ℕ) := physical_analytic_bounds (N n) (a n) (Δ n) (hN n)
      (ha n).le (hHi n) (hΔ n)
  have hgrow (n : ℕ) := physical_scalar_growth (N n) (a n) (B n) (D n) ((L (j n)).card:ℝ)
    (hN n).1 (hLo n) (le_refl _) (le_refl _) (hK n).volLow
  have hNinf : Tendsto N atTop atTop := hInf.comp (tendsto_add_atTop_nat k)
  have hMass : Tendsto (fun n => ((L (j n)).card:ℝ)*a n) atTop atTop :=
    tendsto_atTop_mono (fun n => (hgrow n).2.2)
      ((tendsto_const_mul_atTop_of_pos (show (0:ℝ)<29/1600 by norm_num)).mpr
        ((tendsto_rpow_atTop (show (0:ℝ)<17/16 by norm_num)).comp hNinf))
  have hRare : ∃ c p : ℝ,0<c ∧ 0<p ∧
      (∀ᶠ n in atTop,c*(N n)^p≤a n*B n ∧ c*(N n)^p≤a n*D n) :=
    ⟨1/5120,1/16,by norm_num,by norm_num,Eventually.of_forall fun n => ⟨(hgrow n).1,(hgrow n).2.1⟩⟩
  have he := relative_parity_count_from_physical_growth
    (fun n => L (j n)) (fun n => A (j n)) (fun n => C (j n))
    (fun _=>physicalU) (fun _=>physicalV) (fun n=>p (j n)) Δ (fun n=>t (j n)) a B
    (fun n => (show 2≤10 by norm_num).trans (hK n).room) hNinf
    (fun n => (hK n).endpoint) (fun n => (hK n).even) (fun n => (hK n).cross)
    D (fun n => (hK n).noncross) hRare ha (fun n => (hAnalytic n).1)
    (fun n => (hs n).1) (fun n => (hK n).volSquare) (fun n => (hs n).2.1)
    (fun n => (hK n).adm) (fun n => (hK n).single)
    (fun n => (hAnalytic n).2.1) (fun n => (hAnalytic n).2.2.1)
    hMean hMass analyticDelta analyticDelta_spec.1 analyticDelta_spec.2.1 analyticDelta_spec.2.2.1
      (fun n => (hAnalytic n).2.2.2)
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  apply eventually_atTop.mpr
  refine ⟨m+k,?_⟩
  intro n hn
  have h := hm (n-k) (by omega)
  let Good (i : ℕ) : Prop :=
    let c := (3/2:ℝ)/(Fintype.card (V i→Bool))
    let T := ((exactRoster (L i) (A i) (C i) (t i)).card:ℝ)
    let P := ((exactParityRoster (L i) (A i) (C i) (t i) outsideEndpoints (p i)).card:ℝ)
    c*T≤P ∧ P≤2*c*T
  have hj : j (n-k) = n := Nat.sub_add_cancel (by omega)
  exact Eq.mp (congrArg Good hj) h

end JSP960.BookPrivateCavity.SameM.Reservoir


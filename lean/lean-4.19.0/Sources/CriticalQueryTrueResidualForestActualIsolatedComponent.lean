module

public import CriticalQueryTrueResidualForestUniformIsolation
public import CriticalQueryTrueResidualForestPhysicalWalkAdapters
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem forest_actual_fixed_sample_isolated_decoration_bounds
    (G : SimpleGraph V) [DecidableRel G.Adj] (par : List V→V)
    (D σ δ : ℝ) (B r m k : ℕ)
    (hσ : 0≤σ) (hlo : 0<D-σ) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hD : ∀ x,|((univ.filter (G.Adj x)).card:ℝ)-D|≤σ)
    (hB : ∀ x y,x≠y → (univ.filter (fun z=>G.Adj x z∧G.Adj y z)).card≤B)
    (hr : r<Fintype.card V) (hs : m+1+k≤r)
    (hRoom : 2*((m+1+k:ℕ):ℝ)*(D+σ)≤(Fintype.card V:ℝ)-r)
    (hp : D/(Fintype.card V:ℝ)≤1/2)
    (hDef : (1/(D-σ)+(B:ℝ)/(D-σ))*(k:ℝ)*(((m+1:ℕ):ℝ)+k)≤1) :
    let A := forestAdjMatrix G
    let P := forestHostTransition (univ:Finset V) A
    let w := forestHostStationary (univ:Finset V) A
    (∀ f : V→ℝ,(∑ x,w x*(forestKernelApply univ (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x,w x*(f x)^2)) →
    let n := m+1
    let s := n+k
    let N := Fintype.card V
    let p := D/(N:ℝ)
    let lo := D-σ
    let hi := D+σ
    let b := 1/lo
    let c := (B:ℝ)/lo
    let R := hi/lo
    let E₁ := (N:ℝ)*Real.sqrt (δ^n)+
      (n:ℝ)^2*(b*(1+(N:ℝ)*Real.sqrt (δ^(n/2))))+
      (n:ℝ)^2*((b+c)*(1+(N:ℝ)*Real.sqrt (δ^(n/2)*R)))
    let E₂ := (b+c)*(k:ℝ)*((n:ℝ)+k)
    let E₃ := forestUniformIsolationError N s r B D σ
    let f := forestIsolationReferenceMass N r s p
    let trueM := sliceMean (univ:Finset V) r (forestSampleIsolatedDecoratedCount (n:=n) G A par k)
    f*Real.exp (-E₃)*(lo^s*(1-E₁)*(1-E₂))≤trueM ∧
      trueM≤f*Real.exp E₃*(hi^s*(1+E₁)) := by
  classical
  dsimp only
  intro hL2
  let A := forestAdjMatrix G
  let P := forestHostTransition (univ:Finset V) A
  let w := forestHostStationary (univ:Finset V) A
  let d := forestHostDegree (univ:Finset V) A
  let lo := D-σ
  let hi := D+σ
  let p := D/(Fintype.card V:ℝ)
  let s := m+1+k
  let N := Fintype.card V
  let E := forestUniformIsolationError N s r B D σ
  let f := forestIsolationReferenceMass N r s p
  have hDeg (x : V) : lo≤((univ.filter (G.Adj x)).card:ℝ) ∧
      ((univ.filter (G.Adj x)).card:ℝ)≤hi := by
    unfold lo hi
    obtain ⟨hl,hu⟩ := abs_le.mp (hD x)
    exact ⟨by linarith,by linarith⟩
  have hhi : 0≤hi := by unfold hi; linarith
  have hD0 : 0≤D := by linarith
  obtain ⟨hP,hRow,hCD⟩ := forest_actual_walk_row_and_codegree G lo hlo (fun x=>(hDeg x).1) B hB
  obtain ⟨hS,hw,hwt,hwR,hd,hAP⟩ := forest_actual_walk_stationary G lo hi hlo hDeg
  have hCount := forest_induced_decorated_core_count G A P w d par (1/lo) ((B:ℝ)/lo) δ (hi/lo) lo hi
    (by positivity) (by positivity) hδ hδ1 (by positivity) hlo.le hhi
    (fun x y=>(hP x y).1) (fun x y=>(hP x y).2) hRow
    (by
      intro x y hxy
      refine le_trans ?_ (hCD x y hxy)
      apply sum_le_sum
      intro z _
      by_cases h : G.Adj y z <;> simp [h,P,A])
    hS hw hwt hwR hL2 hd hAP m k
  dsimp only at hCount
  have hC := hCount hDef
  have hNon (x y : V) : 0≤A x y := by
    unfold A
    rw [hAP]
    exact mul_nonneg (hlo.le.trans (hd x).1) (hP x y).1
  have hp1 : p<1 := by linarith
  have hMassT (T : Finset V) (hTc : T.card=s) :
      let M := ((residualClosedHole G univ T).card.choose (r-T.card):ℝ)/
        (((Fintype.card V)-T.card).choose (r-T.card):ℝ)
      0<M ∧ |Real.log (M/(1-p)^((r-T.card)*T.card))|≤E := by
    have hh := forest_isolation_uniform_log_ratio G (univ:Finset V) T r B D σ hD0
      (subset_univ _) (by rw [hTc]; exact hs) (by simpa only [card_univ] using hr)
      (by rw [hTc,card_univ]; exact hRoom) (by simpa only [card_univ] using hp)
      (fun x _=>hD x) (fun x _ y _=>hB x y)
    simpa only [card_univ,hTc,E,N,p] using hh
  have hit := forest_sample_isolated_decoration_sandwich (n:=m+1) G A par k r hs hr.le p E hp1 hNon hMassT
  have hF0 : 0≤f := by
    unfold f forestIsolationReferenceMass
    exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hp1.le) _)
  have hloF : 0≤f*Real.exp (-E) := mul_nonneg hF0 (Real.exp_nonneg _)
  have hHiF : 0≤f*Real.exp E := mul_nonneg hF0 (Real.exp_nonneg _)
  exact ⟨(mul_le_mul_of_nonneg_left hC.1 hloF).trans hit.1,
    hit.2.trans (mul_le_mul_of_nonneg_left hC.2 hHiF)⟩

end
end JSP960.CriticalQuery.FixedSample


module

public import CriticalQueryTrueResidualForestCyclicInducedWeight
public import CriticalQueryTrueResidualForestInducedDecoration
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestSelectedCycleWeight {n : ℕ} [NeZero n] (good : (Fin n→V)→Prop) [DecidablePred good]
    (A : V→V→ℝ) : ℝ :=
  ∑ g : (Fin n→V),if good g then forestCyclicTapeWeight A g else 0

omit [DecidableEq V] in
theorem forest_selected_cycle_degree_sandwich
    {n : ℕ} [NeZero n] (A P : V→V→ℝ) (d : V→ℝ) (good : (Fin n→V)→Prop) [DecidablePred good] (lo hi : ℝ)
    (hP : ∀ x y,0≤P x y) (hlo : 0≤lo)
    (hd : ∀ x,lo≤d x ∧ d x≤hi) (hA : ∀ x y,A x y=d x*P x y) :
    lo^n*forestSelectedCycleWeight (n:=n) good P≤forestSelectedCycleWeight (n:=n) good A ∧
      forestSelectedCycleWeight (n:=n) good A≤hi^n*forestSelectedCycleWeight (n:=n) good P := by
  classical
  have hWt (g : Fin n→V) : forestCyclicTapeWeight A g=
      (∏ i : Fin n,d (g i))*forestCyclicTapeWeight P g := by
    unfold forestCyclicTapeWeight
    rw [←prod_mul_distrib]
    exact prod_congr rfl (fun i _=>hA _ _)
  have hLo (g : Fin n→V) : lo^n≤∏ i : Fin n,d (g i) := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (prod_le_prod₀ (s:=(univ:Finset (Fin n))) (f:=fun _=>lo) (g:=fun i=>d (g i))
        (fun _ _=>hlo) (fun i _=>(hd (g i)).1))
  have hHi (g : Fin n→V) : (∏ i : Fin n,d (g i))≤hi^n := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (prod_le_prod₀ (s:=(univ:Finset (Fin n))) (f:=fun i=>d (g i)) (g:=fun _=>hi)
        (fun i _=>hlo.trans (hd (g i)).1) (fun i _=>(hd (g i)).2))
  have hW (g : Fin n→V) : 0≤forestCyclicTapeWeight P g := prod_nonneg (fun i _=>hP _ _)
  constructor
  · unfold forestSelectedCycleWeight
    rw [mul_sum]
    apply sum_le_sum
    intro g _
    by_cases hg : good g
    · rw [ite_eq_left hg,ite_eq_left hg,hWt]
      exact mul_le_mul_of_nonneg_right (hLo _) (hW _)
    · rw [ite_eq_right hg,ite_eq_right hg,mul_zero]
  · unfold forestSelectedCycleWeight
    rw [mul_sum]
    apply sum_le_sum
    intro g _
    by_cases hg : good g
    · rw [ite_eq_left hg,ite_eq_left hg,hWt]
      exact mul_le_mul_of_nonneg_right (hHi _) (hW _)
    · rw [ite_eq_right hg,ite_eq_right hg,mul_zero]


def forestInducedDecoratedCount {n : ℕ} [NeZero n] (G : SimpleGraph V) (A : V→V→ℝ)
    (par : List V→V) (k : ℕ) : ℝ :=
  ∑ g : (Fin n→V),if forestInducedTape G g then
    forestCyclicTapeWeight A g*
      forestForbiddenDecorationMass A par (forestDecoratedChordBad G par) k (List.ofFn g)
    else 0

theorem forest_induced_decorated_core_count
    (G : SimpleGraph V) (A P : V→V→ℝ) (w d : V→ℝ) (par : List V→V)
    (b c δ R lo hi : ℝ) (hb : 0≤b) (hc : 0≤c) (hδ : 0≤δ) (hδ1 : δ≤1) (hR : 0≤R)
    (hlo : 0≤lo) (hhi : 0≤hi)
    (hP : ∀ x y,0≤P x y) (hCap : ∀ x y,P x y≤b) (hRow : ∀ x,∑ y,P x y=1)
    (hCD : ∀ x y,x≠y → (∑ z,if G.Adj y z then P x z else 0)≤c)
    (hStat : ∀ y,∑ x,w x*P x y=w y)
    (hw : ∀ x,0<w x) (hwt : ∑ x,w x=1) (hwR : ∀ x y,w x/w y≤R)
    (hL2 : ∀ f : V→ℝ,(∑ x,w x*(forestKernelApply univ (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x,w x*(f x)^2))
    (hd : ∀ x,lo≤d x ∧ d x≤hi) (hA : ∀ x y,A x y=d x*P x y)
    (m k : ℕ) :
    let n := m+1
    let E₁ := (Fintype.card V:ℝ)*Real.sqrt (δ^n)+
      (n:ℝ)^2*(b*(1+(Fintype.card V:ℝ)*Real.sqrt (δ^(n/2))))+
      (n:ℝ)^2*((b+c)*(1+(Fintype.card V:ℝ)*Real.sqrt (δ^(n/2)*R)))
    let E₂ := (b+c)*(k:ℝ)*((n:ℝ)+k)
    E₂≤1 →
    lo^(n+k)*(1-E₁)*(1-E₂)≤forestInducedDecoratedCount (n:=n) G A par k ∧
      forestInducedDecoratedCount (n:=n) G A par k≤hi^(n+k)*(1+E₁) := by
  classical
  dsimp only
  intro hE₂
  let n := m+1
  let E₁ := (Fintype.card V:ℝ)*Real.sqrt (δ^n)+
      (n:ℝ)^2*(b*(1+(Fintype.card V:ℝ)*Real.sqrt (δ^(n/2))))+
      (n:ℝ)^2*((b+c)*(1+(Fintype.card V:ℝ)*Real.sqrt (δ^(n/2)*R)))
  let E₂ := (b+c)*(k:ℝ)*((n:ℝ)+k)
  let good := forestInducedTape (n:=n) G
  let Core := forestSelectedCycleWeight good A
  let Deco := forestInducedDecoratedCount (n:=n) G A par k
  let loK := lo^k*(1-E₂)
  have hLoK : 0≤loK := mul_nonneg (pow_nonneg hlo _) (sub_nonneg.mpr hE₂)
  have hAc (x y : V) : 0≤A x y := by rw [hA]; exact mul_nonneg (hlo.trans (hd _).1) (hP _ _)
  have hW (g : Fin n→V) : 0≤forestCyclicTapeWeight A g := prod_nonneg (fun _ _=>hAc _ _)
  have hCore := forest_induced_cyclic_weight_estimate G P w b c δ R hb hc hδ hδ1 hR
    hP hCap hRow hCD hStat hw hwt hwR hL2 m
  dsimp only at hCore
  obtain ⟨hcl,hcu⟩ := abs_le.mp hCore
  have hD := forest_selected_cycle_degree_sandwich A P d good lo hi hP hlo hd hA
  have hCoreL : lo^n*(1-E₁)≤Core :=
    (mul_le_mul_of_nonneg_left (by
      unfold forestSelectedCycleWeight good E₁
      linarith only [hcl]) (pow_nonneg hlo _)).trans hD.1
  have hCoreU : Core≤hi^n*(1+E₁) :=
    hD.2.trans (mul_le_mul_of_nonneg_left (by
      unfold forestSelectedCycleWeight good E₁
      linarith only [hcu]) (pow_nonneg hhi _))
  have hDecoL : Core*loK≤Deco := by
    unfold Core forestSelectedCycleWeight Deco forestInducedDecoratedCount
    rw [sum_mul]
    apply sum_le_sum
    intro g _
    by_cases hg : forestInducedTape G g
    · rw [ite_eq_left hg,ite_eq_left hg]
      apply mul_le_mul_of_nonneg_left _ (hW g)
      have hh := (forest_induced_decoration_physical_count G A P d par lo hi b c hlo hhi hb hc
        hP hCap hRow hCD hd hA k (List.ofFn g)).1
      simpa only [loK,E₂,List.length_ofFn] using hh
    · rw [ite_eq_right hg,ite_eq_right hg,zero_mul]
  have hDecoU : Deco≤Core*hi^k := by
    unfold Core forestSelectedCycleWeight Deco forestInducedDecoratedCount
    rw [sum_mul]
    apply sum_le_sum
    intro g _
    by_cases hg : forestInducedTape G g
    · rw [ite_eq_left hg,ite_eq_left hg]
      exact mul_le_mul_of_nonneg_left
        (forest_induced_decoration_physical_count G A P d par lo hi b c hlo hhi hb hc
          hP hCap hRow hCD hd hA k (List.ofFn g)).2 (hW g)
    · rw [ite_eq_right hg,ite_eq_right hg,zero_mul]
  change lo^(n+k)*(1-E₁)*(1-E₂)≤Deco ∧ Deco≤hi^(n+k)*(1+E₁)
  refine ⟨le_trans ?_ hDecoL,hDecoU.trans ?_⟩
  · rw [pow_add,show lo^n*lo^k*(1-E₁)*(1-E₂)=(lo^n*(1-E₁))*loK by unfold loK; ring]
    exact mul_le_mul_of_nonneg_right hCoreL hLoK
  · rw [pow_add,show hi^n*hi^k*(1+E₁)=(hi^n*(1+E₁))*hi^k by ring]
    exact mul_le_mul_of_nonneg_right hCoreU (pow_nonneg hhi _)

end
end JSP960.CriticalQuery.FixedSample


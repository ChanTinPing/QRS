module

public import CriticalQuerySurvivalRecursion
public import CriticalQueryNarrowGeneration
@[expose] public section

/-!
# The reference private tree really has the O(1/R) height survival bound
This is valid before any labels are equated or re-used. The two sibling
blocks are chosen on the actual fixed host; no neighbor-degree symmetry
assumption is needed beyond the displayed Perron vector inequalities.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

def branchSurvival (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) : ℕ→V→ℝ
  | 0,_ => 1
  | k+1,x => aliveParent (neighbors G x) (fun z => p*branchSurvival G p k z)

omit [DecidableEq V] [Nonempty V] in
theorem branchSurvival_unit (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (h0 : 0≤p) (h1 : p≤1) (k : ℕ) (x : V) :
    0≤branchSurvival G p k x ∧ branchSurvival G p k x≤1 := by
  induction k generalizing x with
  | zero => simp [branchSurvival]
  | succ k ih =>
    have h (y : V) : 0≤p*branchSurvival G p k y ∧ p*branchSurvival G p k y≤1 :=
      ⟨mul_nonneg h0 (ih y).1, (mul_le_mul h1 (ih y).2 (ih y).1 zero_le_one).trans_eq (mul_one _)⟩
    simp only [branchSurvival,aliveParent]
    refine ⟨sub_nonneg.mpr (prod_le_one₀ (fun z _ => sub_nonneg.mpr (h z).2) (fun z _ => by
      linarith [(h z).1])), ?_⟩
    exact sub_le_self _ (prod_nonneg fun z _ => sub_nonneg.mpr (h z).2)

omit [Fintype V] [Nonempty V] in
theorem bounded_weight_subset (F : Finset V) (t : V→ℝ) (L M : ℝ)
    (ht : ∀ z∈F,t z≤M) (h : L≤∑ z∈F,t z) :
    ∃ A⊆F, L≤(∑ z∈A,t z) ∧ (∑ z∈A,t z)≤max 0 (L+M) := by
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨∅,empty_subset _,by simpa using h,by simp⟩
  | @insert z F hz ih =>
    by_cases hf : L≤∑ x∈F,t x
    · obtain ⟨A,hA,h1,h2⟩ := ih (fun x hx => ht x (mem_insert_of_mem hx)) hf
      exact ⟨A,hA.trans (subset_insert _ _),h1,h2⟩
    · refine ⟨insert z F,Subset.rfl,h,?_⟩
      rw [sum_insert hz]
      have hz' := ht z (mem_insert_self _ _)
      exact (show t z+(∑ x∈F,t x)≤L+M by linarith).trans (le_max_right _ _)

omit [Fintype V] [Nonempty V] [DecidableEq V] in
theorem aliveParent_mono (F : Finset V) (r s : V→ℝ)
    (hr : ∀ z∈F,r z≤s z) (hs : ∀ z∈F,s z≤1) :
    aliveParent F r ≤ aliveParent F s := by
  unfold aliveParent
  apply sub_le_sub_left
  exact prod_le_prod₀ (fun z hz => sub_nonneg.mpr (hs z hz))
    (fun z hz => sub_le_sub_left (hr z hz) _)

/-- Explicit O(1/R): the initial tree lives at a single true host label.
The terminal-host spectral eigenvalue may be slightly supercritical.
Only this fixed-length survival estimate is used in the two-stage cap. -/
theorem branchSurvival_nearcritical (G : SimpleGraph V) [DecidableRel G.Adj]
    (p ν C : ℝ) (h0 : 0≤p) (hp : p≤1/16) (hν : 1≤ν) (hν2 : ν≤2) (hC : 0≤C)
    (φ : V→ℝ) (hφ : ∀ x, 1/2≤φ x ∧ φ x≤2)
    (hEig : ∀ x, hostStep G p φ x=ν*φ x)
    (R : ℕ) (hR : 0<R) (hNear : ν≤1+C/R) (x : V) :
    branchSurvival G p R x ≤ 20736*Real.exp (2*C)/R := by
  let a := fun k : ℕ => (univ : Finset V).sup' univ_nonempty
    (fun z => branchSurvival G p k z/φ z)
  have hφ0 (z : V) : 0<φ z := by linarith [(hφ z).1]
  have ha (k : ℕ) (z : V) : branchSurvival G p k z/φ z≤a k :=
    le_sup' (fun z => branchSurvival G p k z/φ z) (mem_univ z)
  have ha0 (k : ℕ) : 0≤a k :=
    (div_nonneg (branchSurvival_unit G p h0 (by linarith) k x).1 (hφ0 x).le).trans (ha k x)
  have ha2 (k : ℕ) : a k≤2 := by
    apply sup'_le
    intro z _
    exact (div_le_iff₀ (hφ0 z)).mpr (by
      linarith [(branchSurvival_unit G p h0 (by linarith) k z).2,(hφ z).1])
  have hrec (k : ℕ) : a (k+1)≤ν*a k-(1/10368:ℝ)*(a k)^2 := by
    apply sup'_le
    intro z _
    let F := neighbors G z
    let s := fun y => p*φ y
    let t := fun y => a k*s y
    have hs0 (y : V) : 0≤s y := mul_nonneg h0 (hφ0 y).le
    have hs1 (y : V) : s y≤1/8 := by
      exact (mul_le_mul hp (hφ y).2 (hφ0 y).le (by norm_num)).trans_eq (by norm_num)
    have hF : (∑ y∈F,s y)=ν*φ z := by rw [← mul_sum]; exact hEig z
    have hF1 : (1/2:ℝ)≤∑ y∈F,s y := by
      rw [hF]
      exact (hφ z).1.trans (le_mul_of_one_le_left (hφ0 z).le hν)
    have hF4 : (∑ y∈F,s y)≤4 := by
      rw [hF]
      exact (mul_le_mul hν2 (hφ z).2 (hφ0 z).le (by norm_num)).trans_eq (by norm_num)
    obtain ⟨A,hAF,hA0,hA1⟩ := bounded_weight_subset F s (1/8) (1/8)
      (fun y _ => hs1 y) (by linarith)
    have hA1' : (∑ y∈A,s y)≤1/4 := hA1.trans_eq (by norm_num)
    let B := F\A
    have hAB : A∪B=F := by rw [union_comm]; exact sdiff_union_of_subset hAF
    have hBs : (∑ y∈B,s y)+(∑ y∈A,s y)=∑ y∈F,s y := sum_sdiff hAF
    have hB0 : (1/8:ℝ)≤∑ y∈B,s y := by linarith
    have hB4 : (∑ y∈B,s y)≤4 := by linarith
    have hA4 : (∑ y∈A,s y)≤4 := by linarith
    have hU (T : Finset V) (hh0 : (1/8:ℝ)≤∑ y∈T,s y) (hh1 : (∑ y∈T,s y)≤4) :
        (1/8:ℝ)*a k≤(∑ y∈T,t y) ∧ (∑ y∈T,t y)≤8 := by
      simp only [t,← mul_sum]
      refine ⟨(mul_le_mul_of_nonneg_left hh0 (ha0 k)).trans_eq' (mul_comm _ _),?_⟩
      exact (mul_le_mul (ha2 k) hh1 (by linarith) (by norm_num)).trans_eq (by norm_num)
    have ht (y : V) : 0≤t y ∧ t y≤1 :=
      ⟨mul_nonneg (ha0 k) (hs0 y),
        (mul_le_mul (ha2 k) (hs1 y) (hs0 y) (by norm_num)).trans (by norm_num)⟩
    have hquad := aliveParent_quadratic A B disjoint_sdiff t (a k) (1/8) 8 (ha0 k)
      (by norm_num) (by norm_num) (fun y _ => ht y) (hU A hA0 hA4).1
      (hU B hB0 hB4).1 (hU A hA0 hA4).2 (hU B hB0 hB4).2
    rw [hAB] at hquad
    have hmono : branchSurvival G p (k+1) z≤aliveParent F t := by
      apply aliveParent_mono
      · intro y _
        have hy := (div_le_iff₀ (hφ0 y)).mp (ha k y)
        dsimp [t,s]
        nlinarith [mul_le_mul_of_nonneg_left hy h0]
      · exact fun y _ => (ht y).2
    have hsum : (∑ y∈F,t y)=a k*(ν*φ z) := by simp only [t,← mul_sum,hF]
    rw [hsum] at hquad
    apply (div_le_iff₀ (hφ0 z)).mpr
    have hq := hmono.trans hquad
    norm_num at hq
    have hloss := mul_le_mul_of_nonneg_right (hφ z).2 (show 0≤(1/10368:ℝ)*(a k)^2 by positivity)
    nlinarith
  have hr := reciprocal_survival_recursion ν (1/10368) a hν (by norm_num) ha0 hrec R hR
  have hmax := nearcritical_power_R ν C R (by linarith) hC hR hNear
  have hR0 : (0:ℝ)<R := by exact_mod_cast hR
  have hb := (div_le_iff₀ (hφ0 x)).mp (ha R x)
  apply hb.trans
  have hdiv := (div_le_div_iff_of_pos_right (show 0<(1/10368:ℝ)*R by positivity)).mpr hmax
  calc
    a R*φ x ≤ (Real.exp (2*C)/((1/10368:ℝ)*R))*2 :=
      mul_le_mul (hr.trans hdiv) (hφ x).2 (hφ0 x).le (by positivity)
    _ = _ := by field_simp [hR0.ne']; ring

#print axioms branchSurvival_nearcritical
end
end JSP960.CriticalQuery.FixedSample

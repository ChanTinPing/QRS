module

public import ERGridMask
@[expose] public section

/-! Integrate one edge endpoint at a time. The test may depend
arbitrarily on both scalar priors, subject to continuity. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour Response.ER.Probe
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

variable {P : ER.Law} {μ : ProbabilityMeasure (T k)}

def symVec (k : ℕ) (s : UnitInterval) (_a : Fin k) := (1-s.val)/(k:ℝ)
def livePair (x y : Fin k → ℝ) := 1 - ∑ a, x a * y a

theorem pair_swap (x y : Fin k → ℝ) : livePair x y = livePair y x := by
  unfold livePair
  simp_rw [mul_comm (x _) (y _)]

include hk in
theorem pair_q (s t : UnitInterval) :
    livePair (symVec k s) (symVec k t) = q k s t := by
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  unfold livePair symVec q
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem Balanced.half_pair (h : Balanced P μ)
    (g : UnitInterval → ℝ) (cg : Continuous g) (x : Fin k → ℝ) :
    (∫ t, g t.1 * livePair x t.2.val ∂μ.toMeasure) =
      ∫ s, g s * livePair x (symVec k s) ∂P.toMeasure := by
  have aux {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
      [BorelSpace X] (m : ProbabilityMeasure X) (s : X → UnitInterval) (cs : Continuous s)
      (v : X → Fin k → ℝ) (cv : ∀ a, Continuous fun z => v z a) :
      (∫ z, g (s z) * livePair x (v z) ∂m.toMeasure) =
        (∫ z, g (s z) ∂m.toMeasure) - ∑ a, (∫ z, (g (s z) * x a) * v z a ∂m.toMeasure) := by
    have ct (a) : Continuous fun z => (g (s z) * x a) * v z a :=
      ((cg.comp cs).mul continuous_const).mul (cv a)
    rw [← integral_finsetSum _ (fun a _ => (ct a).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),
      ← integral_sub ((show Continuous (fun z => g (s z)) from cg.comp cs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((continuous_finsetSum univ fun a _ => ct a).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      simp only [livePair,mul_sub,mul_one,mul_sum,mul_assoc])
  rw [aux μ Prod.fst continuous_fst (fun t => t.2.val) Mask.hard_cont,
    aux P (fun s => s) continuous_id (symVec k) (fun a => by unfold symVec; fun_prop)]
  exact congrArg₂ (· - ·) (h.1 ⟨g,cg⟩)
    (sum_congr rfl fun a _ => h.2 ⟨fun s => g s * x a,cg.mul continuous_const⟩ a)

include hk in
theorem Balanced.pair (h : Balanced P μ)
    (g : UnitInterval → UnitInterval → ℝ) (cg : Continuous (Function.uncurry g)) :
    (∫ z, g z.1.1 z.2.1 * livePair z.1.2.val z.2.2.val ∂μ.toMeasure.prod μ.toMeasure) =
      ∫ z, g z.1 z.2 * q k z.1 z.2 ∂P.toMeasure.prod P.toMeasure := by
  have hl : Continuous (fun z : T k × T k => ∑ a, z.1.2.val a * z.2.2.val a) :=
    continuous_finsetSum (Finset.univ : Finset (Fin k)) fun a _ =>
      ((Mask.hard_cont a).comp continuous_fst).mul ((Mask.hard_cont a).comp continuous_snd)
  have hl' : Continuous (fun z : T k × T k => livePair z.1.2.val z.2.2.val) :=
    continuous_const.sub hl
  have left : Continuous (fun z : T k × T k =>
      g z.1.1 z.2.1 * livePair z.1.2.val z.2.2.val) :=
    (cg.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).mul hl'
  have right : Continuous (fun z : UnitInterval × UnitInterval => g z.1 z.2 * q k z.1 z.2) :=
    cg.mul (by unfold q; fun_prop)
  have hs (a : Fin k) : Continuous (fun z : T k × UnitInterval => symVec k z.2 a) := by
    unfold symVec
    fun_prop
  have hm : Continuous (fun z : T k × UnitInterval => ∑ a, z.1.2.val a * symVec k z.2 a) :=
    continuous_finsetSum (Finset.univ : Finset (Fin k)) fun a _ =>
      ((Mask.hard_cont a).comp continuous_fst).mul (hs a)
  have hm' : Continuous (fun z : T k × UnitInterval => livePair z.1.2.val (symVec k z.2)) :=
    continuous_const.sub hm
  have mid : Continuous (fun z : T k × UnitInterval =>
      g z.1.1 z.2 * livePair z.1.2.val (symVec k z.2)) :=
    (cg.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul hm'
  rw [integral_prod _ (left.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_prod_symm _ (right.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have sw : (∫ x, ∫ t, g x.1 t * livePair x.2.val (symVec k t) ∂P.toMeasure ∂μ.toMeasure) =
      ∫ t, ∫ x, g x.1 t * livePair x.2.val (symVec k t) ∂μ.toMeasure ∂P.toMeasure :=
    integral_integral_swap (mid.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  refine Eq.trans ?_ (sw.trans ?_)
  · exact integral_congr_ae (Eventually.of_forall fun x =>
      h.half_pair (g x.1) (cg.comp ((continuous_const (y:=x.1)).prodMk continuous_id)) x.2.val)
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only [← pair_q hk,pair_swap _ (symVec k t)]
  exact h.half_pair (fun s => g s t) (cg.comp (continuous_id.prodMk (continuous_const (y:=t)))) (symVec k t)

#print axioms Balanced.pair
end Response.ERLower.Chart

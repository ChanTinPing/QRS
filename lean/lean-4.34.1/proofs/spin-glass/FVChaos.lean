module

public import FVChaosSite
public import Gauge
public import CylinderSymmetry
@[expose] public section

/-!
# Symmetric finite-variance disorder and oscillation at every site

A finite gauge flips all requested spins and fixes an arbitrary prescribed
finite set of coupling coordinates. The one-coordinate symmetry gives
preservation of the entire disorder. A single full-measure set works for
all sites in the same deterministic exhaustion.
-/

namespace FVChaos
open MeasureTheory Filter FVExterior BoundaryGap SpinReweight ChainBoundary Real
open InfiniteExterior (Ω naturalCut)
open Gauge (sign)
open scoped Topology
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}
variable {L : ℕ} {z : ℤ} {U : Finset ℤ}

def Symmetric (ν : Measure ℝ) : Prop := ν.map (fun x : ℝ => -x) = ν

theorem preserving (hs : Symmetric ν) (U : Finset ℤ) :
    MeasurePreserving (Gauge.flip U) (μ ν) (μ ν) := by
  let f := fun (e : ℤ × ℤ) (x : ℝ) => sign U e.1 * sign U e.2 * x
  have hf (e : ℤ × ℤ) : Measurable (f e) := by unfold f; fun_prop
  have hm (e : ℤ × ℤ) : ν.map (f e) = ν := by
    by_cases h₁ : e.1 ∈ U <;> by_cases h₂ : e.2 ∈ U <;>
      simp only [f, Gauge.sign, h₁, h₂, ↓reduceIte, neg_mul, mul_neg, neg_neg, one_mul]
    · exact Measure.map_id
    · exact hs
    · exact hs
    · exact Measure.map_id
  refine ⟨by unfold Gauge.flip; fun_prop, ?_⟩
  exact (Measure.infinitePi_map_pi (fun _ : ℤ × ℤ => ν) hf).trans
    (congrArg Measure.infinitePi (funext hm))

private theorem cut_flip (hU : (U : Set ℤ) ⊆ Set.Ico z (z + L))
    (σ : ℝ) (i : Fin L) (n : ℕ) (ω : Ω) :
    naturalCut z σ i n (Gauge.flip U ω) = sign U (z + i.val) * naturalCut z σ i n ω := by
  unfold naturalCut
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hl : z - 1 - k ∉ U := by
    intro h
    have := (hU h).1
    omega
  have hr : z + L + k ∉ U := by
    intro h
    have := (hU h).2
    omega
  simp only [Gauge.flip, sign, ite_eq_right hl, ite_eq_right hr]
  ring

theorem exterior_flip (hU : (U : Set ℤ) ⊆ Set.Ico z (z + L)) (hσ : 1/2 < σ)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν) :
    ∀ᵐ ω ∂μ ν, ∀ i : Fin L, (project L z σ (Gauge.flip U ω)).2 i =
      sign U (z + i.val) * (project L z σ ω).2 i := by
  filter_upwards [all_exteriors_ae hσ hm hv] with ω ha
  intro i
  have ht : Tendsto (fun n => naturalCut z σ i n (Gauge.flip U ω)) atTop
      (𝓝 (sign U (z + i.val) * (project L z σ ω).2 i)) :=
    ((ha L z i).const_mul (sign U (z + i.val))).congr
      (fun _ => (cut_flip hU σ i _ ω).symm)
  exact ht.limsup_eq

private def spins (U : Finset ℤ) (z : ℤ) (L : ℕ) : Equiv.Perm (SpinChain.Spin L) :=
  let f := fun (x : SpinChain.Spin L) (i : Fin L) => if z + i.val ∈ U then !(x i) else x i
  have hf : Function.Involutive f := by
    intro x
    funext i
    unfold f
    split <;> simp_all
  ⟨f, f, hf, hf⟩

private theorem spins_sign (U : Finset ℤ) (z : ℤ) (x : SpinChain.Spin L) (i : Fin L) :
    SpinChain.sign (spins U z L x) i = sign U (z + i.val) * SpinChain.sign x i := by
  simp only [SpinChain.sign, dite_eq_left i.isLt]
  change (if (if z + i.val ∈ U then !(x i) else x i) then (1 : ℝ) else -1) =
    sign U (z + i.val) * (if x i then 1 else -1)
  unfold sign
  by_cases h : z + i.val ∈ U <;> cases hx : x i <;> simp [h]

private theorem spins_word {w : List ℤ} (hw : ∀ i ∈ w, i ∈ Set.Ico z (z + L))
    (hu : ∀ i ∈ w, i ∈ U) (x : SpinChain.Spin L) :
    word z (spins U z L x) w = (-1:ℝ)^w.length * word z x w := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    have hi := hw i (List.mem_cons_self ..)
    simp only [Set.mem_Ico] at hi
    let k : Fin L := ⟨(i-z).toNat,by omega⟩
    have hk : z + k.val = i := by dsimp [k]; omega
    have ht : bit z i (spins U z L x) = -bit z i x := by
      simp only [bit, ite_eq_left hi.1]
      change SpinChain.sign (spins U z L x) k = -SpinChain.sign x k
      rw [spins_sign, hk, sign, ite_eq_left (hu i (List.mem_cons_self ..)), neg_one_mul]
    change bit z i (spins U z L x) * word z (spins U z L x) w =
      (-1:ℝ)^(w.length+1) * (bit z i x * word z x w)
    rw [ht, ih (fun a ha => hw a (List.mem_cons_of_mem i ha))
      (fun a ha => hu a (List.mem_cons_of_mem i ha)), pow_succ]
    ring

private theorem word_flip (β : ℝ) (ω : Ω)
    (hω : ∀ i : Fin L, (project L z σ (Gauge.flip U ω)).2 i =
      sign U (z + i.val) * (project L z σ ω).2 i)
    {w : List ℤ} (hw : ∀ i ∈ w, i ∈ Set.Ico z (z + L)) (hu : ∀ i ∈ w, i ∈ U) :
    moment β σ z (project L z σ (Gauge.flip U ω)) 1 w =
      (-1:ℝ)^w.length * moment β σ z (project L z σ ω) 1 w := by
  let c := fun _ : Fin L => (1:ℝ)
  let d := project L z σ ω
  let d' := project L z σ (Gauge.flip U ω)
  let T := spins U z L
  have he (y : SpinChain.Spin L) : SpinChain.energy false σ d'.1 (T y) =
      SpinChain.energy false σ d.1 y := by
    unfold SpinChain.energy
    refine Finset.sum_congr rfl fun e _ => ?_
    have hh : d'.1 e = sign U (z + e.1.val) * sign U (z + e.2.val) * d.1 e := rfl
    unfold T
    rw [hh, spins_sign, spins_sign]
    unfold sign
    split_ifs <;> ring
  have hf (y : SpinChain.Spin L) : charge c d'.2 (T y) = charge c d.2 y := by
    unfold charge vec
    refine Finset.sum_congr rfl fun k _ => ?_
    have hh : d'.2 k = sign U (z + k.val) * d.2 k := hω k
    unfold T
    rw [hh, spins_sign]
    unfold sign
    split <;> ring
  have hr (y : SpinChain.Spin L) :
      Covariance.ray (fun x => exp (β * charge c d'.2 x))
        (SpinChain.energy false σ d'.1) β (T y) =
      Covariance.ray (fun x => exp (β * charge c d.2 x)) (SpinChain.energy false σ d.1) β y := by
    rw [Covariance.ray, Covariance.ray, he, hf]
  have hl (y : SpinChain.Spin L) : law β σ c d' (T y) = law β σ c d y := by
    unfold law Covariance.law Covariance.norm
    rw [hr, ← Equiv.sum_comp T (Covariance.ray (fun x => exp (β * charge c d'.2 x))
      (SpinChain.energy false σ d'.1) β)]
    simp only [hr]
  change Covariance.mean (law β σ c d') (fun x => word z x w) =
    (-1:ℝ)^w.length * Covariance.mean (law β σ c d) (fun x => word z x w)
  unfold Covariance.mean
  rw [← Equiv.sum_comp T (fun x => law β σ c d' x * word z x w), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hl]
  unfold T
  rw [spins_word hw hu]
  ring

theorem words_flip (β : ℝ) (hσ : 1/2 < σ)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    (hj : Middle j) (U : Finset ℤ) :
    ∀ᵐ ω ∂μ ν, ∀ᶠ n in atTop, ∀ w : List ℤ, (∀ i ∈ w, i ∈ U) →
      mean β σ j w n (Gauge.flip U ω) = (-1:ℝ)^w.length * mean β σ j w n ω := by
  have hu : ∀ᶠ n in atTop, ∀ i ∈ U, i ∈ block j n := by
    apply (eventually_all_finset U).mpr
    exact fun i _ => eventually_atTop.2 (exhaust hj i)
  have h (n : ℕ) : ∀ᵐ ω ∂μ ν, (∀ i ∈ U, i ∈ block j n) →
      ∀ w : List ℤ, (∀ i ∈ w, i ∈ U) →
      mean β σ j w n (Gauge.flip U ω) = (-1:ℝ)^w.length * mean β σ j w n ω := by
    by_cases hU : ∀ i ∈ U, i ∈ block j n
    · have hsub : (U : Set ℤ) ⊆ Set.Ico (left j n) (left j n + BoundaryGap.size n) :=
        fun {_} hi => hU _ hi
      filter_upwards [exterior_flip hsub hσ hm hv] with ω hω
      exact fun _ _ hw => word_flip β ω hω (fun a ha => hU _ (hw a ha)) hw
    · exact Eventually.of_forall fun _ hh => False.elim (hU hh)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact hu.mono fun n hn => hω n hn

theorem sign_symmetry (β : ℝ) (hσ : 1/2 < σ)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    (hs : Symmetric ν) (hj : Middle j) (i : ℤ) :
    ∀ᵐ ω ∂μ ν, limsup (fun n => mean β σ j [i] n ω) atTop =
      -liminf (fun n => mean β σ j [i] n ω) atTop := by
  apply CylinderSymmetry.symmetry (measurable_mean β σ j [i])
    (fun _ _ => moment_abs _ _ _ _ _ _)
  intro S
  let U := insert i (S.image Prod.fst ∪ S.image Prod.snd)
  have hi : i ∈ U := Finset.mem_insert_self _ _
  refine ⟨Gauge.flip U, preserving hs U, ?_, ?_⟩
  · intro ω e he
    have h₁ : e.1 ∈ U :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))
    have h₂ : e.2 ∈ U :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd he))
    simp [Gauge.flip, Gauge.sign, h₁, h₂]
  · filter_upwards [words_flip β hσ hm hv hj U] with ω hω
    filter_upwards [hω] with n hn
    simpa only [List.length_singleton, pow_one, neg_one_mul] using hn [i] (by simp [hi])

def Oscillates (ν : Measure ℝ) (σ β : ℝ) (j : Selection) : Prop :=
  ∀ᵐ ω ∂μ ν, ∀ i : ℤ,
    limsup (fun n => mean β σ j [i] n ω) atTop =
      -liminf (fun n => mean β σ j [i] n ω) atTop ∧
      0 < limsup (fun n => mean β σ j [i] n ω) atTop

/-- The fixed-site assertion holds simultaneously for all integer sites,
in the very exhaustion witnessing failure of weak uniqueness. -/
theorem oscillation (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hσ : 1/2 < σ) (hb : 0 < β)
    (hs : Symmetric ν) (hj : Middle j)
    (hn : ¬ ∀ᵐ ω ∂μ ν, Tendsto (fun n => WeakUniqueness.contrast project β σ j n ω)
      atTop (𝓝 0)) :
    Oscillates ν σ β j := by
  filter_upwards [all_sites hi hm hv hb hj hn,
    ae_all_iff.mpr (sign_symmetry β hσ hm hv hs hj)] with ω hw he
  intro i
  exact ⟨he i, CylinderSymmetry.positive (fun _ => moment_abs _ _ _ _ _ _) (he i) (hw i)⟩

end
end FVChaos

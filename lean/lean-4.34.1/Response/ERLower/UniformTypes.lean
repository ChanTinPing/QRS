module

public import Response.ERLower.TypeUpper
@[expose] public section

open Finset Filter Real Response.ER Response.ER.Profile Response.Regular Response.Overlap
open scoped Topology
noncomputable section
namespace Response.ERLower

/-- Uniform mixed-region estimate over all actual degree/colour histogram types.
The degree-class count may grow, provided its *joint histogram* price is sublinear. -/
theorem mixed_extension_upper {C : Type} [Fintype C] [DecidableEq C]
    {k d δ b : ℝ}
    (n m K : ℕ → ℕ) (g : ∀ i, Fin (n i) → Fin (K i))
    (val : ∀ i, Fin (K i) → ℕ) (v : ∀ i, Fin (m i) × Bool → Fin (n i))
    (s : ∀ i, Finset (Fin (n i) → C × C))
    (q : ∀ i, (Fin (n i) → C × C) → Fin (K i) → Probe.Law (C × C))
    (Q : ∀ i, (Fin (n i) → C × C) → ℕ → Probe.Law (C × C))
    (P : ∀ i, (Fin (n i) → C × C) → Probe.Law (C × C)) (r : ℕ → ℝ)
    (H : Window k d) (hd : 0 < d) (hcard : k = Fintype.card C)
    (hδ : 0 < δ) (hu : δ ≤ 0.001) (ht : 100 * exp 2 * δ ≤ 0.05)
    (hb : 512 ≤ δ^2 * log k)
    (hpos : ∀ i, 0 < n i) (hn : Tendsto (fun i => (n i : ℝ)) atTop atTop)
    (hm : Tendsto (fun i => (m i : ℝ) / n i) atTop (𝓝 (d/2)))
    (hr : Tendsto (fun i => r i / n i) atTop (𝓝 0))
    (htypes : Tendsto (fun i => (K i : ℝ) * log ((n i : ℝ)+1) / n i) atTop (𝓝 0))
    (hphys : ∀ i, histogram (v i) = val i ∘ g i)
    (hρ : ∀ j, Tendsto (fun i => degreeMass (g i) (val i) j) atTop (𝓝 (poissonMass d j)))
    (hQ : ∀ i a c, Q i a (val i c) = q i a c)
    (hjoint : ∀ i a, a ∈ s i → Joint (g i) a (q i a))
    (hsock : ∀ i a, a ∈ s i → Typical (Fin (m i) × Bool) (P i a) (histogram (a ∘ v i)))
    (hrow : ∀ j a ε, 0 < ε → ∀ᶠ i in atTop, ∀ f ∈ s i,
      |degreeMass (g i) (val i) j * ((∑ b, (Q i f j).w (a,b)) - 1/k)| < ε)
    (hcol : ∀ j b ε, 0 < ε → ∀ᶠ i in atTop, ∀ f ∈ s i,
      |degreeMass (g i) (val i) j * ((∑ a, (Q i f j).w (a,b)) - 1/k)| < ε)
    (hcut : ∀ i a, a ∈ s i → Mixed k δ (P i a))
    (hb' : 2 * ordinary k d - 0.4 / k < b) :
    ∀ᶠ i in atTop, pairCount (v i) (s i) (r i) ≤ exp ((n i : ℝ) * b) := by
  obtain ⟨c,hc0,hc1⟩ := exists_between hb'
  let type := fun i (f : Fin (n i) → C × C) => histogram (fun x => (g i x,f x))
  let bucket := fun i f => (s i).filter (fun a => type i a = type i f)
  have hper : ∀ᶠ i in atTop, ∀ f : {f // f ∈ s i},
      pairCount (v i) (bucket i f.val) (r i) ≤ exp ((n i : ℝ) * c) := by
    apply eventual_all_types
    intro φ f hφ
    have hbkt (i : ℕ) : (f i).val ∈ bucket (φ i) (f i).val :=
      mem_filter.mpr ⟨(f i).property,rfl⟩
    have hbJ (i : ℕ) (a : Fin (n (φ i)) → C × C) (ha : a ∈ bucket (φ i) (f i).val) :
        Joint (g (φ i)) a (q (φ i) (f i).val) := by
      intro j x
      have he := (mem_filter.mp ha).2
      change histogram (fun v => (g (φ i) v,a v)) =
        histogram (fun v => (g (φ i) v,(f i).val v)) at he
      rw [he]
      exact hjoint _ _ (f i).property j x
    have hbP (i : ℕ) (a : Fin (n (φ i)) → C × C) (ha : a ∈ bucket (φ i) (f i).val) :
        Typical (Fin (m (φ i)) × Bool) (P (φ i) (f i).val) (histogram (a ∘ v (φ i))) := by
      intro x
      rw [socket_histogram _ _ _ (hphys _) a _ (hbJ i a ha),
        ← socket_histogram _ _ _ (hphys _) (f i).val _ (hjoint _ _ (f i).property)]
      exact hsock _ _ (f i).property x
    have hrw (j : ℕ) (a : C) : Tendsto (fun i => degreeMass (g (φ i)) (val (φ i)) j *
        ((∑ b, (Q (φ i) (f i).val j).w (a,b)) - 1/k)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε he
      filter_upwards [hφ.tendsto_atTop.eventually (hrow j a ε he)] with i hi
      simpa only [Real.dist_eq,sub_zero] using hi _ (f i).property
    have hcl (j : ℕ) (b : C) : Tendsto (fun i => degreeMass (g (φ i)) (val (φ i)) j *
        ((∑ a, (Q (φ i) (f i).val j).w (a,b)) - 1/k)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε he
      filter_upwards [hφ.tendsto_atTop.eventually (hcol j b ε he)] with i hi
      simpa only [Real.dist_eq,sub_zero] using hi _ (f i).property
    exact mixed_type_subsequence (n ∘ φ) (m ∘ φ) (K ∘ φ) (fun i => g (φ i))
      (fun i => val (φ i)) (fun i => v (φ i)) (fun i => bucket (φ i) (f i).val)
      (fun i => (f i).val) (fun i => q (φ i) (f i).val) (fun i => Q (φ i) (f i).val)
      (fun i => P (φ i) (f i).val) (r ∘ φ) H hd hcard hδ hu ht hb
      (fun i => hpos (φ i)) (hn.comp hφ.tendsto_atTop) (hm.comp hφ.tendsto_atTop)
      (hr.comp hφ.tendsto_atTop) (fun i => hphys (φ i)) (fun j => (hρ j).comp hφ.tendsto_atTop)
      (fun i a => hQ (φ i) (f i).val a) hbJ hbP hbkt hrw hcl
      (fun i => hcut _ _ (f i).property) hc0
  have hc : Tendsto (fun i => (Fintype.card (C × C) : ℝ) *
      ((K i : ℝ) * log ((n i : ℝ)+1) / n i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using htypes.const_mul (Fintype.card (C × C) : ℝ)
  filter_upwards [hper,hc.eventually (gt_mem_nhds (sub_pos.mpr hc1))] with i hi hl
  have h := joint_histogram_sum (g i) (v i) (s i) (r i)
    (B := exp ((n i : ℝ) * c)) (by positivity) (fun a ha => hi ⟨a,ha⟩)
  apply h.trans
  simp only [Fintype.card_fin,Fintype.card_prod]
  rw [← exp_log (by positivity : 0 < (n i : ℝ) + 1),← exp_nat_mul,← exp_add,exp_le_exp]
  have hp : 0 < (n i : ℝ) := by exact_mod_cast hpos i
  rw [← mul_div_assoc, div_lt_iff₀ hp] at hl
  simp only [Fintype.card_prod,Nat.cast_mul] at hl
  push_cast
  nlinarith only [hl]

end Response.ERLower

#print axioms Response.ERLower.mixed_extension_upper

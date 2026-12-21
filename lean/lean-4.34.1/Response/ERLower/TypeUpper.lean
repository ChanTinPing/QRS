module

public import Response.ERLower.Mixture
@[expose] public section

open Finset Filter Real Response.ER Response.ER.Profile Response.Regular Response.Overlap
open scoped Topology
noncomputable section
namespace Response.ERLower

/-- A sequence of actual buckets has a mixed subsequence estimate under only
degree-frequency convergence, a matched physical moment, and soft balance budgets.
No limit of entropy or of the socket matrix is supplied as a premise. -/
theorem mixed_type_subsequence {C : Type} [Fintype C] [DecidableEq C]
    {k d δ b : ℝ}
    (n m K : ℕ → ℕ) (g : ∀ i, Fin (n i) → Fin (K i))
    (val : ∀ i, Fin (K i) → ℕ) (v : ∀ i, Fin (m i) × Bool → Fin (n i))
    (s : ∀ i, Finset (Fin (n i) → C × C)) (rep : ∀ i, Fin (n i) → C × C)
    (q : ∀ i, Fin (K i) → Probe.Law (C × C)) (Q : ℕ → ℕ → Probe.Law (C × C))
    (P : ℕ → Probe.Law (C × C)) (r : ℕ → ℝ)
    (H : Window k d) (hd : 0 < d) (hcard : k = Fintype.card C)
    (hδ : 0 < δ) (hu : δ ≤ 0.001) (ht : 100 * exp 2 * δ ≤ 0.05)
    (hb : 512 ≤ δ^2 * log k)
    (hpos : ∀ i, 0 < n i) (hn : Tendsto (fun i => (n i : ℝ)) atTop atTop)
    (hm : Tendsto (fun i => (m i : ℝ) / n i) atTop (𝓝 (d/2)))
    (hr : Tendsto (fun i => r i / n i) atTop (𝓝 0))
    (hphys : ∀ i, histogram (v i) = val i ∘ g i)
    (hρ : ∀ j, Tendsto (fun i => degreeMass (g i) (val i) j) atTop (𝓝 (poissonMass d j)))
    (hQ : ∀ i a, Q i (val i a) = q i a)
    (hjoint : ∀ i a, a ∈ s i → Joint (g i) a (q i))
    (hsock : ∀ i a, a ∈ s i → Typical (Fin (m i) × Bool) (P i) (histogram (a ∘ v i)))
    (hrep : ∀ i, rep i ∈ s i)
    (hrow : ∀ j a, Tendsto (fun i => degreeMass (g i) (val i) j *
      ((∑ b, (Q i j).w (a,b)) - 1/k)) atTop (𝓝 0))
    (hcol : ∀ j b, Tendsto (fun i => degreeMass (g i) (val i) j *
      ((∑ a, (Q i j).w (a,b)) - 1/k)) atTop (𝓝 0))
    (hcut : ∀ i, Mixed k δ (P i))
    (hb' : 2 * ordinary k d - 0.4 / k < b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ i in atTop,
      pairCount (v (φ i)) (s (φ i)) (r (φ i)) ≤ exp ((n (φ i) : ℝ) * b) := by
  let A : ℕ → Option ℕ → Probe.Law (C × C) := fun i u => u.elim (P i) (Q i)
  obtain ⟨a,φ,hφ,ha⟩ := law_family_subsequence A
  let p := a none
  let ψ : ℕ → Probe.Law (C × C) := fun j => a (some j)
  let ρ : ℕ → ℕ → ℝ := fun i => degreeMass (g (φ i)) (val (φ i))
  let D : ℕ → ℝ := fun i => (Fintype.card (Fin (m (φ i)) × Bool) : ℝ) / n (φ i)
  have hP (a : C × C) : Tendsto (fun i => (P (φ i)).w a) atTop (𝓝 (p.w a)) := ha none a
  have hΨ (j : ℕ) (a : C × C) :
      Tendsto (fun i => (Q (φ i) j).w a) atTop (𝓝 ((ψ j).w a)) := ha (some j) a
  have hrho (j : ℕ) : Tendsto (fun i => ρ i j) atTop (𝓝 (poissonMass d j)) :=
    (hρ j).comp hφ.tendsto_atTop
  have hnr (i j : ℕ) : 0 ≤ ρ i j := degreeMass_nonneg (g (φ i)) (val (φ i)) j
  have htr (i : ℕ) : HasSum (ρ i) 1 := degreeMass_total _ _ (by simpa only [Fintype.card_fin] using hpos (φ i))
  have htm (i : ℕ) : HasSum (fun j => ρ i j * (j : ℝ)) (D i) :=
    by simpa only [D,ρ,Fintype.card_fin] using degreeMass_socket_total _ _ _ (hphys (φ i))
  have hD : Tendsto D atTop (𝓝 d) := by
    convert ((hm.comp hφ.tendsto_atTop).mul_const 2) using 1
    · ext i
      simp only [D,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,
        Nat.cast_ofNat, Function.comp_apply]
      ring
    · congr 1
      ring
  have hphysical (i : ℕ) (c : C × C) :
      HasSum (fun j => (ρ i j * (j : ℝ)) * (Q (φ i) j).w c) (D i * (P (φ i)).w c) :=
    by simpa only [D,ρ,Fintype.card_fin] using
      degreeMass_socket_coordinate _ _ _ (hphys (φ i)) (rep (φ i)) (q (φ i)) _ _
        (hQ (φ i)) (hjoint _ _ (hrep _)) (hsock _ _ (hrep _)) c
  have hmix := socket_mixture hd.le hnr htm hD hrho hΨ hP hphysical
  have hbal (f : C → C × C) (h : ∀ j, Tendsto (fun i =>
      degreeMass (g i) (val i) j * ((∑ a, (Q i j).w (f a)) - 1/k)) atTop (𝓝 0))
      (j : ℕ) : ∑ a, (ψ j).w (f a) = 1/k := by
    have hz := (hrho j).mul ((tendsto_finsetSum univ (fun a _ => hΨ j (f a))).sub
      (tendsto_const_nhds (x := 1/k)))
    have hm := tendsto_nhds_unique hz ((h j).comp hφ.tendsto_atTop)
    have hpj : 0 < poissonMass d j := by unfold poissonMass; positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hpj.ne')
  have hR (j : ℕ) (a : C) : ∑ b, (ψ j).w (a,b) = 1/k := hbal (fun b => (a,b)) (fun j => hrow j a) j
  have hC (j : ℕ) (b : C) : ∑ a, (ψ j).w (a,b) = 1/k := hbal (fun a => (a,b)) (fun j => hcol j b) j
  let X := fun a b : C => k * p.w (a,b)
  let Y := fun (j : ℕ) (a b : C) => k * (ψ j).w (a,b)
  have hk : 0 < k := by linarith [H.size]
  have hx : Bistochastic X := bistochastic_of_mixture hd hk hmix hR hC
  have hy (j : ℕ) (a : C) : Row k (Y j a) := by
    refine ⟨hcard,fun b => mul_nonneg hk.le ((ψ j).nonneg (a,b)),?_⟩
    simp only [Y, ← mul_sum, hR]
    field_simp
  have hlim : Mixed k δ p := mixed_closed hP (fun i => hcut (φ i))
  have he : Tendsto (fun i => lines (g (φ i)) (q (φ i)) / n (φ i)) atTop
      (𝓝 (∑' j, poissonMass d j * entropy (ψ j))) := by
    apply (poisson_entropy_limit hd.le hnr htr hrho hΨ).congr'
    refine Eventually.of_forall (fun i => ?_)
    simpa only [ρ,Fintype.card_fin] using (degreeMass_lines (g (φ i)) _ _ _ (hQ (φ i))).tsum_eq
  refine ⟨φ,hφ,?_⟩
  apply mixed_extension_limit (n ∘ φ) (m ∘ φ) (fun i => Fin (K (φ i)))
    (fun i => g (φ i)) (fun i => v (φ i)) (fun i => s (φ i)) (fun i => q (φ i)) (P ∘ φ) (r ∘ φ)
    H hd hx hcard hδ hu ht hb hlim.1 hlim.2 hy (normalized_mixture hd hmix) ?_ ?_
    (hn.comp hφ.tendsto_atTop) (hm.comp hφ.tendsto_atTop) (hr.comp hφ.tendsto_atTop)
    he hP (fun i => hjoint (φ i)) (fun i => hsock (φ i)) hb'
  · intro a b
    unfold X
    field_simp
  · intro i a b
    unfold Y
    field_simp

end Response.ERLower

#print axioms Response.ERLower.mixed_type_subsequence

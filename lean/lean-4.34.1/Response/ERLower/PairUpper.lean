module

public import Response.ER.RateLimit
public import Response.Regular.Classify
@[expose] public section

open Finset Real Filter Response.ER Response.ER.Profile Response.Regular Response.Overlap
open scoped Topology
noncomputable section

namespace Response.ERLower

/-- One actual degree/extension-type bucket. The degree label set may vary with the
graph size; the alphabet of the two extension colours does not. -/
theorem mixed_extension_limit {C : Type} [Fintype C] [DecidableEq C]
    {k d δ b : ℝ} {p : Probe.Law (C × C)} {X : C → C → ℝ}
    {Y : ℕ → C → C → ℝ} {Q : ℕ → Probe.Law (C × C)}
    (n m : ℕ → ℕ) (D : ℕ → Type) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (g : ∀ i, Fin (n i) → D i) (v : ∀ i, Fin (m i) × Bool → Fin (n i))
    (s : ∀ i, Finset (Fin (n i) → C × C))
    (q : ∀ i, D i → Probe.Law (C × C)) (P : ℕ → Probe.Law (C × C)) (r : ℕ → ℝ)
    (H : Window k d) (hd : 0 < d) (hX : Bistochastic X) (hcard : k = Fintype.card C)
    (hδ : 0 < δ) (hu : δ ≤ 0.001) (ht : 100 * exp 2 * δ ≤ 0.05)
    (hb : 512 ≤ δ^2 * log k)
    (hbig : ∃ a b, δ ≤ X a b) (hsmall : ∃ a, ∀ b, X a b ≤ 1 - δ)
    (hY : ∀ i a, Row k (Y i a))
    (hmix : ∀ a b, HasSum (fun i => poissonMass d i * ((i : ℝ) / d * Y i a b)) (X a b))
    (hp : ∀ a b, p.w (a,b) = X a b / k)
    (hQ : ∀ i a b, (Q i).w (a,b) = Y i a b / k)
    (hn : Tendsto (fun i => (n i : ℝ)) atTop atTop)
    (hm : Tendsto (fun i => (m i : ℝ) / n i) atTop (𝓝 (d/2)))
    (hr : Tendsto (fun i => r i / n i) atTop (𝓝 0))
    (hline : Tendsto (fun i => lines (g i) (q i) / n i) atTop
      (𝓝 (∑' j, poissonMass d j * entropy (Q j))))
    (hP : ∀ a, Tendsto (fun i => (P i).w a) atTop (𝓝 (p.w a)))
    (hjoint : ∀ i a, a ∈ s i → Joint (g i) a (q i))
    (hsock : ∀ i a, a ∈ s i → Typical (Fin (m i) × Bool) (P i) (histogram (a ∘ v i)))
    (hb' : 2 * ordinary k d - 0.4 / k < b) :
    ∀ᶠ i in atTop, pairCount (v i) (s i) (r i) ≤ exp ((n i : ℝ) * b) := by
  have hk₂ : 2 < k := by linarith [H.size]
  refine rate_bound (n := fun i => (n i : ℝ)) (m := fun i => (m i : ℝ))
    (L := fun i => lines (g i) (q i)) (Z := fun i => pairCount (v i) (s i) (r i))
    hn hm hd hr hline hP (legal_pos hX hk₂ hp) ?_ ?_
  · intro t ht₀ i
    have h := extensions (g i) (v i) (s i) (q i) (P i) (hjoint i) (hsock i) (r i) ht₀
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
      Nat.cast_ofNat] using h
  · exact (mixed_rate H hX hcard hδ hu ht hb hbig hsmall hY hmix hp hQ).trans_lt hb'

/-- If every cofinal sequence of selected types has a subsequence on which
the desired bound is eventual, then the bound is eventually uniform over types.
The types may form a different space at every size. -/
theorem eventual_all_types {T : ℕ → Type*} (Good : (i : ℕ) → T i → Prop)
    (h : ∀ (φ : ℕ → ℕ) (a : ∀ j, T (φ j)), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ j in atTop, Good (φ (ψ j)) (a (ψ j))) :
    ∀ᶠ i in atTop, ∀ a : T i, Good i a := by
  classical
  by_contra hfail
  have hbad (j : ℕ) : ∃ i ≥ j, ∃ a : T i, ¬ Good i a := by
    by_contra! hnone
    apply hfail
    filter_upwards [eventually_ge_atTop j] with i hi
    exact hnone i hi
  choose next hstep witness hfalse using hbad
  let z : ℕ → ℕ := Nat.rec 0 (fun _ q => next q + 1)
  let φ : ℕ → ℕ := fun j => next (z j)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ (fun j => by
    change next (z j) < next (next (z j) + 1)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hstep _))
  obtain ⟨ψ, _, hψ⟩ := h φ (fun j => witness (z j)) hφ
  obtain ⟨j, hj⟩ := hψ.exists
  exact hfalse (z (ψ j)) hj

/-- Union the actual type buckets *after* the per-type bound is uniform.
Each extension assignment belongs to one classifier fibre. -/
theorem extension_type_sum {V I C T : Type} [Fintype V] [Fintype I] [Fintype C]
    [DecidableEq V] [DecidableEq I] [DecidableEq C] [DecidableEq T]
    (v : I × Bool → V) (s : Finset (V → C × C)) (types : Finset T)
    (tag : (V → C × C) → T) (r : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (htag : ∀ a ∈ s, tag a ∈ types)
    (hlocal : ∀ t ∈ types, pairCount v (s.filter (fun a => tag a = t)) r ≤ B) :
    pairCount v s r ≤ (types.card : ℝ) * B := by
  have hs (u : Finset (V → C × C)) :
      pairCount v u r = ∑ a ∈ u, shuffled (a ∘ v) (budget clash r) := by
    unfold pairCount shuffled
    rw [sum_comm, sum_div]
    rfl
  rw [hs]
  apply classify_sum s types tag (fun a => shuffled (a ∘ v) (budget clash r)) hB htag
  intro a ha
  rw [← hs]
  exact hlocal (tag a) (htag a ha)

end Response.ERLower

#print axioms Response.ERLower.mixed_extension_limit
#print axioms Response.ERLower.eventual_all_types
#print axioms Response.ERLower.extension_type_sum

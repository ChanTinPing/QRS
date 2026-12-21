module

public import ZigzagProfileClip
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Residue FibreRepair

structure Tests (n x b k : ℕ) (H ε : ℝ) : Prop where
  first : ∀ (P : Finset (Block n)) (V : Block n) (f : ℕ),
    OnResidue P V x b k f →
    let β := topTilt x k b
    let θ := lowSingleField x k b f 1
    1-ε ≤ finiteMean (clipped P V b θ β (screen P V b θ β H))
  sparse : ∀ (V V' : Block n) (P Q : Finset (Block n)) (f L : ℕ),
      OnResidue P V x b k f → OnResidue Q V' x b k f →
      4*b*L ≤ x → ∀ (Ω : Equiv.Perm V → Equiv.Perm V' → Prop),
      (∀ σ τ, Ω σ τ → sparseSide V' (Slots.rename σ.symm P) Q b L τ) →
      (∀ σ τ, Ω σ τ → sparseSide V (Slots.rename τ.symm Q) P b L σ) →
      let β := topTilt x k b
      let θ := lowSingleField x k b f 1
      (∑ σ, ∑ τ ∈ univ.filter (Ω σ),
        doubleMass (Slots.rename σ.symm P) (Slots.rename τ.symm Q) V V' b θ β /
          (singleMass (Slots.rename σ.symm P) V b θ β *
            singleMass (Slots.rename τ.symm Q) V' b θ β)) ≤
        (1+ε)*(x.factorial:ℝ)^2

theorem tests_window {n x k b : ℕ → ℕ} {a d p ε ζ : ℝ} {H : ℕ → ℝ}
    (h : Peak n b a) (g : Peak x b d) (hx : OrderAt n (fun i => (x i:ℝ)) 1)
    (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (ht : OrderAt n (fun i => topTilt (x i) (k i) (b i)) p)
    (ha : 6/5 < a) (hd : 3/2 < d) (pneg : p < 0) (phase : a+p < 6/5)
    (close : a+2*p < 1) (triple : 2*a+3*p < 2) (ep : 0 < ε)
    (hH : OrderAt x H ζ) (hp : 0 < ζ) (hs : 2-d < ζ) :
    ∀ᶠ i in atTop, Tests (n i) (x i) (b i) (k i) (H i) ε := by
  have hS : OrderAt x (fun i => topPoissonMean (x i) (k i) (b i)) (2-d) := by
    have e := (hk.nat 2).div g.amount
    norm_num at e
    exact e.cong (Eventually.of_forall fun i => (topPoissonMean_expected (x i) (k i) (b i)).symm)
  have hB := ((((OrderAt.fixed g.large (by norm_num : (0:ℝ)<4)).mul
    (g.small.nat 2)).add hS g.large).add (OrderAt.fixed g.large zero_lt_one) g.large)
  have hz := hB.smaller (hH.div (OrderAt.fixed g.large (by norm_num : (0:ℝ)<2))) g.large
    (by simp only [max_lt_iff];push_cast; exact ⟨⟨by linarith,by linarith⟩,by linarith⟩)
  have hE := (OrderAt.fixed g.large (show 0 < 2*|log ε|+1 by positivity)).smaller hH g.large hp
  have hb := cross_sparse_window h g hx hk ht ha hd pneg phase close triple ep
  have hm := cross_mass_window h g hx hk ht ha (by linarith) pneg phase close triple zero_lt_one
  filter_upwards [hz,hE,hb,hm,
    g.lt,g.big.eventually (eventually_ge_atTop 2),hk.pos]
    with i hi he ht' hu hbx hb' hk'
  refine ⟨?_,ht'⟩
  intro P V f hP β θ
  have hb2 : 2 ≤ b i := by exact_mod_cast hb'
  refine screen_first hP (by omega) (by exact_mod_cast hk') hbx.le rfl
    (hu P P V V f hP.size hP.size hP.sub hP.sub hP.dis hP.dis hP.cap hP.cap
      hP.edges hP.edges hP.edge_le (hP.top_le (by omega))) ?_
  apply (le_log_iff_exp_le ep).mp
  linarith only [he,hi,neg_le_abs (log ε)]

#print axioms tests_window
end Response.Zigzag.Replica.Profile

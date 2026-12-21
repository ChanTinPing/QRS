module

public import Response.ERLower.PairTarget
public import Response.ERLower.PortfolioWitness
@[expose] public section

/-! The final transfer accepts an ordinary real public experiment:
all averaged quantities are for its original public law, and the
factory never has to produce an ordered iid endpoint law. -/
open Finset Real Filter Response.ER Response.ER.Profile Response.ER.Probe Response.Regular
open scoped Classical Topology
noncomputable section
namespace Response.ERLower
open Response.SATGraph

variable {D : ℕ → Type} [∀ i,Fintype (D i)]
variable {M H R : ℕ → ℕ} {k : ℕ} {d : ℝ}

def host (i : ℕ) := i+2

instance hostNeq (i : ℕ) : NeZero (host i) := ⟨by unfold host;omega⟩
instance hostNontrivial (i : ℕ) : Nontrivial (Fin (host i)) :=
  (Fintype.one_lt_card_iff_nontrivial (α:=Fin (host i))).mp (by rw [Fintype.card_fin]; unfold host; omega)

theorem raw_of_public_factory (q : ∀ i,Probe.Law (D i))
    (w : ∀ i,D i → PairWord (Fin (host i)) (M i))
    (Q : ∀ i,D i → Probe.Law (ObservedPairs (M i) (H i)))
    (hd : 0<d)
    (hDens : Tendsto (fun i => 2*(M i:ℝ)/host i) atTop (𝓝 d))
    (hCost : Tendsto (fun i => avg (q i) (fun t => flatCost (Q i t))/(host i:ℝ)) atTop (𝓝 0))
    (hBudget : Tendsto (fun i => ((R i:ℝ)+H i)/(host i:ℝ)) atTop (𝓝 0))
    (hColour : ∀ᶠ i : ℕ in atTop,3/4≤avg (q i) (fun t =>
       avg (Q i t) (oldPairPossible k (R i) (w i t))))
    (hSource : ∀ a : ℕ,0<a → Tendsto (fun i => avg (q i)
      (fun t => degreeShort (poissonMass d) (w i t) a)) atTop (𝓝 0)) :
    RawRepair k d := by
  intro η hη
  have hN : Tendsto host atTop atTop := tendsto_atTop.2 (fun n =>
    (eventually_ge_atTop n).mono (fun i hi => show n ≤ i+2 by omega))
  have hloss := portfolio_edits_poisson q w hd hN hDens hSource
  have hMass := ((hDens.sub (tendsto_const_nhds (x:=d))).abs).eventually (gt_mem_nhds (by simpa : |d-d|<η))
  have hRN : Tendsto (fun i => (host i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hbig := hRN.eventually (eventually_ge_atTop (2/η))
  have hp := hCost.eventually (gt_mem_nhds hη)
  have hb := hBudget.eventually (gt_mem_nhds (show (0:ℝ)<η/4 by positivity))
  have hl := hloss.eventually (gt_mem_nhds (show (0:ℝ)<η/16 by positivity))
  have Hall : ∀ᶠ i : ℕ in atTop, ∃ (r : ℕ) (p : Probe.Law (PairWord (Fin (host i)) (M i))),
      |(M i:ℝ)-d/2*host i|≤η*host i ∧ (r:ℝ)≤η*host i ∧
      flatCost p≤η*host i ∧ 1/2≤avg p (possible k r) := by
    filter_upwards [hMass,hbig,hp,hb,hl,hColour] with i hMi hBi hPi hRi hLi hCi
    have hN0 : 0<(host i:ℝ) := by exact_mod_cast (NeZero.pos (host i))
    have hM0 : |(M i:ℝ)-d/2*host i|≤η*host i := by
      have he : (M i:ℝ)-d/2*host i=(2*(M i:ℝ)/(host i:ℝ)-d)*((host i:ℝ)/2) := by
        field_simp
      rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤(host i:ℝ)/2)]
      have hMi' : |2*(M i:ℝ)/(host i:ℝ)-d|<η := hMi
      linarith only [mul_le_mul_of_nonneg_right hMi'.le (by positivity : 0≤(host i:ℝ)/2),
        mul_pos hη hN0]
    let e := avg (q i) (fun t => pairEditRate (w i t))
    let s := ⌈4*(host i:ℝ)*e⌉₊
    have hen : 0≤e := Probe.nonneg _ (fun t => Probe.nonneg _ (fun v => by positivity))
    have hceil : 4*(host i:ℝ)*e≤s := Nat.le_ceil _
    have hceil' : (s:ℝ)<4*(host i:ℝ)*e+1 := Nat.ceil_lt_add_one (by positivity)
    have hcost : avg (q i) (fun t => flatCost (Q i t))≤η*host i := ((div_lt_iff₀ hN0).mp hPi).le
    have hR0 : (R i:ℝ)+H i < (η/4)*host i := (div_lt_iff₀ hN0).mp hRi
    have hB0 : 2≤η*(host i:ℝ) := by
      have h' := (div_le_iff₀ hη).mp hBi
      linarith
    have he : 4*(host i:ℝ)*e≤η*(host i:ℝ)/4 := by
      have hLi' : e<η/16 := hLi
      linarith only [mul_le_mul_of_nonneg_left hLi'.le (show 0≤4*(host i:ℝ) by positivity)]
    obtain ⟨p,hp,hs⟩ := word_from_public_budget (s:=s) (r:=R i) (h:=H i) (k:=k)
      (q i) (Q i) (w i) hcost hCi (by linarith only [hceil])
    refine ⟨R i+H i+s,p,hM0,?_,hp,hs⟩
    push_cast
    linarith only [hR0,hB0,he,hceil']
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.mp Hall
  filter_upwards [eventually_ge_atTop (i₀+2)] with n hn
  intro inst
  have Hn : ∃ i,n=host i := ⟨n-2,by unfold host; omega⟩
  obtain ⟨i,rfl⟩ := Hn
  have hi : i₀ ≤ i := by unfold host at hn; omega
  obtain ⟨r,p,hh,hb,hc,hs⟩ := hi₀ i hi
  exact ⟨M i,r,p,hh,hb,hc,hs⟩

end Response.ERLower

#print axioms Response.ERLower.raw_of_public_factory

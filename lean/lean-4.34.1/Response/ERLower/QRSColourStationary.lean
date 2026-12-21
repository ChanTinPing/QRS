module

public import Response.ERLower.QRSColourER
@[expose] public section

/-! At a finite report extremum the actual cavity pushforward, not its
unweighted version, has the same law on the reported fibres. A finite
list of indices may include arbitrary duplicate records. The Poisson
statement explicitly requires that the output law is represented by
the common finite report list. -/
open scoped Classical BigOperators Topology
open Finset Real Response.ER Response.ER.Channel Filter
noncomputable section
namespace Response.ERLower.QRSColour

variable {I : Type} [Fintype I] {k : ℕ}

def edgeTest (K : ℝ) (c p : I → ℝ) (P : I → Fin k → ℝ) (z : ℝ × (Fin k → ℝ)) :=
  ∑ i,c i*kernel K (p i) z.1 (P i) z.2

theorem mixed_energy_test {J : Type} [Fintype J] (K : ℝ) (c p : I → ℝ)
    (P : I → Fin k → ℝ) (w q : J → ℝ) (Q : J → Fin k → ℝ) :
    mixedEnergy K c p P w q Q = ∑ j,w j*edgeTest K c p P (q j,Q j) := by
  unfold mixedEnergy edgeTest
  rw [sum_comm]
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

def degreeReport (hk : 2≤k) (p p₀ : I → Letter k) (v : I → ℝ) (n : ℕ)
    (f : ℝ × (Fin k → ℝ) → ℝ) :=
  ∑ y : Fin n → I, degreeWeight p p₀ v y*f (symmetricCavityPrior hk p₀ y,degreeOut p y)

def poissonReport (hk : 2≤k) (p p₀ : I → Letter k) (v : I → ℝ) (d : ℝ)
    (f : ℝ × (Fin k → ℝ) → ℝ) :=
  ∑' n,poissonMass d n*degreeReport hk p p₀ v n f

theorem actual_regular_stationary_finReport (hk : 2≤k) (n : ℕ)
    (p p₀ : I → Letter k) (v w u : I → ℝ) (hu : ∀ i a,(p₀ i).p a=u i)
    (hbase : ∀ i j, 0≤(k:ℝ)*u i*u j ∧ (k:ℝ)*u i*u j<1)
    (hb : Balanced (fun i => w i-v i) u (fun i => (p i).p))
    (hpush : ∀ f, degreeReport hk p p₀ v n f=∑ i,w i*f (u i,(p i).p))
    (hmax : ∀ᶠ t in 𝓝[>] (0:ℝ),
      degreeStar (n+1) p p₀ (fun i => v i+t*(w i-v i))-
        (n+1:ℝ)/2*edgeEnergy k (fun i => v i+t*(w i-v i)) u (fun i => (p i).p) ≤
      degreeStar (n+1) p p₀ v-(n+1:ℝ)/2*edgeEnergy k v u (fun i => (p i).p)) :
    ∀ i, (∑ j∈featureFibre u (fun i => (p i).p) i,w j)=
      ∑ j∈featureFibre u (fun i => (p i).p) i,v j := by
  have hK : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hJ := actual_regular_star_variation (n:=n) p p₀ v _ u (symmetricCavityPrior hk p₀)
    hu (symmetric_cavity_exact hk p₀ u hu) hb
  have ha :
      mixedEnergy k (fun i => w i-v i) u (fun i => (p i).p)
        (degreeWeight (n:=n) p p₀ v) (symmetricCavityPrior hk p₀) (degreeOut p) =
      mixedEnergy k (fun i => w i-v i) u (fun i => (p i).p) w u (fun i => (p i).p) := by
    rw [mixed_energy_test,mixed_energy_test]
    exact hpush _
  rw [ha] at hJ
  exact stationary_on_finite_report_fibres k ((n:ℝ)+1) v w u (fun i => (p i).p) _ hK
    (by positivity) hbase (fun i => (p i).nn) (fun i => (p i).sub) hb hJ (by simpa only [zero_mul,add_zero] using hmax)

theorem actual_er_stationary_finReport (hk : 2≤k) {d : ℝ} (hd : 0<d)
    (p p₀ : I → Letter k) (v w u : I → ℝ) (hu : ∀ i a,(p₀ i).p a=u i)
    (hbase : ∀ i j, 0≤(k:ℝ)*u i*u j ∧ (k:ℝ)*u i*u j<1)
    (hb : Balanced (fun i => w i-v i) u (fun i => (p i).p))
    (hpush : ∀ f, poissonReport hk p p₀ v d f=∑ i,w i*f (u i,(p i).p))
    (hmax : ∀ᶠ t in 𝓝[>] (0:ℝ),
      erStar d p p₀ (fun i => v i+t*(w i-v i))-
        d/2*edgeEnergy k (fun i => v i+t*(w i-v i)) u (fun i => (p i).p) ≤
      erStar d p p₀ v-d/2*edgeEnergy k v u (fun i => (p i).p)) :
    ∀ i, (∑ j∈featureFibre u (fun i => (p i).p) i,w j)=
      ∑ j∈featureFibre u (fun i => (p i).p) i,v j := by
  have hK : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hJ := actual_er_star_variation hk hd.le p p₀ v _ u hu hb
  have ha :
      (∑' n,poissonMass d n*erCavityRead hk p p₀ v (fun i => w i-v i) u n) =
      mixedEnergy k (fun i => w i-v i) u (fun i => (p i).p) w u (fun i => (p i).p) := by
    simp_rw [erCavityRead,mixed_energy_test]
    exact hpush _
  rw [ha] at hJ
  exact stationary_on_finite_report_fibres k d v w u (fun i => (p i).p) _ hK
    hd hbase (fun i => (p i).nn) (fun i => (p i).sub) hb hJ (by simpa only [zero_mul,add_zero] using hmax)

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.actual_regular_stationary_finReport
#print axioms Response.ERLower.QRSColour.actual_er_stationary_finReport
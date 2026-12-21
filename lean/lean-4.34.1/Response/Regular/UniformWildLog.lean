module

public import Response.Regular.UniformHardLarge
public import Response.Regular.WildEndpointLog
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

def WildInputs {C : Type*} [Fintype C] [DecidableEq C] (a : Labels C) (p : Labels C → ℝ) :=
  let k := (Fintype.card C:ℝ)
  SoftEnvelope Prod.fst p (alternatives a.1) k ∧
  SoftEnvelope Prod.snd p (alternatives a.2) k ∧
  ∀ i ∈ alternatives a.1, ∀ j ∈ alternatives a.2, p (i,j) ≤ softH k

theorem uniform_wild_log (C : ℝ) {t : ℝ}
    (ht : 0 < t) (hb : t ≤ 1/2) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, ∀ p : ℝ, |(d:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k d = Y p k d →
      ∀ (ν : TwoWords (Fin k) d → ℝ) (H : Labels (Fin k) → Labels (Fin k) → ℝ),
      PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
      (∀ a b, H a b = H b a) →
      let K := Fintype.card (Fin k)
      let J := tensor (C:=Fin k) (q p K) p
      let T := budgetFactor (cappedTable H J t) H J (pairPort p) (tinyRow H)
      let F := starPath (centres (d:=d)) wordPorts (pairedLaw p) T
      ∀ a, 0 < fiber centres ν a → WildInputs a (bareInput p T a 1) →
        log (F a 1) - deriv (F a) 0 ≤ (1/10^12)*log K := by
  filter_upwards [uniform_selected C ht hb,uniform_scale_data C,uniform_caps C,
    uniform_soft_rates C ht,uniform_wild_scale,eventually_ge_atTop (2:ℕ),
    uniform_derivative C ht hb (le_refl 20000000),
    uniform_unit_derivative 20000000 (by norm_num)] with k result sc caps rates price hk dif un
  intro d p win band fp ν H law pos c sym K J T F a ha wild
  let M := slotDiscount K d t
  have k' : K = k := Fintype.card_fin k
  have hK : 1 ≤ (K:ℝ) := by rw [k']; exact_mod_cast (show 1 ≤ k by omega)
  have kp := zero_lt_one.trans_le hK
  obtain ⟨s,hm,r,sel⟩ := result d p win band fp ν H law pos c sym
  obtain ⟨b,v,w⟩ := bounded_sizes H s r (sc d p win band).2.1 a
  have h := dif d p win band fp ν H law pos c sym a
  have u : |deriv (F a) 0| ≤ 1 := by
    have un' : ∀ x V W e : ℝ, V ≤ 3 → W ≤ 12 → e ≤ 3 →
        |x| ≤ derivativeBase 20000000 K * reciprocalRoot K * V +
          derivativeBase 20000000 K * (reciprocalRoot K)^2 * W + derivativeCap 20000000 K*e →
          |x| ≤ 1 := by rw [k']; exact un
    exact un' _ _ _ _ v w b h
  obtain ⟨scale,cap⟩ := endpoint_inputs ht hb law pos c s r (sc d p win band)
    (caps d p win band fp) a
  obtain ⟨_,hp,hh,small,hq,_,nt,norm,_⟩ := s
  have qp : q p (Fintype.card (Fin k)) ≠ 0 := by linarith
  obtain ⟨n,unit⟩ := bare_law hp hh small qp (show (0:ℝ) ≤ 1 by norm_num) le_rfl T nt a (norm a)
  have e := endpoint_sets (by linarith) qp T a d hm n scale cap
  have pw : pairDegree a ≤ 4 := by
    rcases a with ⟨i,j⟩
    cases i <;> cases j <;> simp [pairDegree,missingDegree]
  have sr : SoftRates K (2*M*exp 1) ((d+1:ℕ):ℝ) (softH K) (softZ K) (softY K) := by
    unfold M; rw [k']; exact rates d win
  have m : 0 ≤ M := zero_le_one.trans hm
  exact wild_endpoint_log hK pw (sel a ha).2.1 e
    (soft_activity a _ n unit rfl kp (by positivity) (Nat.cast_nonneg _)
      (by unfold softH; positivity) sr wild.1 wild.2.1 wild.2.2) (by rw [k']; exact price) u

end Response.Regular

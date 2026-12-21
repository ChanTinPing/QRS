module

public import Response.Regular.EndpointInputs
public import Response.Regular.UniformHardRows
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem uniform_hard_log (C : ℝ) {η t : ℝ} (tiny : η ≤ 1/10^13)
    (ht : 0 < t) (hb : t ≤ 1/2) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, ∀ p : ℝ, |(d:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k d = Y p k d →
      ∀ (ν : TwoWords (Fin k) d → ℝ) (H : Labels (Fin k) → Labels (Fin k) → ℝ),
      PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
      (∀ a b, H a b = H b a) →
      (∀ i j, fiber centres ν (some i,some j) ≤ η/((k:ℝ)-1)) →
      let K := Fintype.card (Fin k)
      let J := tensor (C:=Fin k) (q p K) p
      let T := budgetFactor (cappedTable H J t) H J (pairPort p) (tinyRow H)
      let M := slotDiscount K d t
      let F := starPath (centres (d:=d)) wordPorts (pairedLaw p) T
      ∀ a, 0 < fiber centres ν a → hardPair a = true →
        log (F a 1) ≤ endpointPenalty K ((d+1:ℕ):ℝ) M (rowError H J a) := by
  filter_upwards [uniform_selected C ht hb,uniform_scale_data C,uniform_caps C,
    eventually_ge_atTop (10^15:ℕ)] with k result scales caps hk
  intro d p win band fp ν H law pos c sym cut K J T M F a ha hard
  obtain ⟨s,hm,r,sel⟩ := result d p win band fp ν H law pos c sym
  have h : 10^15 ≤ (Fintype.card (Fin k):ℝ) := by rw [Fintype.card_fin]; exact_mod_cast hk
  have few := (hard_input_rows h ht hb law pos tiny (by simpa using cut) s r a hard).2
  obtain ⟨sc,cap⟩ := endpoint_inputs ht hb law pos c s r (scales d p win band)
    (caps d p win band fp) a
  obtain ⟨_,hp,hh,small,hq,_,nt,norm,_⟩ := s
  have qp : q p (Fintype.card (Fin k)) ≠ 0 := by linarith
  obtain ⟨n,u⟩ := bare_law hp hh small qp (show (0:ℝ) ≤ 1 by norm_num) le_rfl T nt a (norm a)
  refine hard_endpoint_log (by linarith) qp T a hard d hm n u sc cap ?_ (sel a ha).2.1
  have e : bareInput p T a 1 = fun x => letterBase p a x*T a x := by
    funext x
    change letterBase p a x + 1*(letterBase p a x*(T a x-1)) = _
    ring
  rw [e]
  exact few

end Response.Regular

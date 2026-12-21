module

public import Response.ER.Binomial
public import Response.ER.Moments
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Delay
open Probe
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]

abbrev Sample (V : Type) (m : ℕ) := Fin m → V × V

def inputs (V : Type) [Fintype V] [Nontrivial V] (m : ℕ) : Probe.Law (Sample V m) :=
  iid (Probe.uniform (V × V)) (Fin m)

def expose : (m : ℕ) → Sample V m → Graph V → Graph V
  | 0, _, G => G
  | m+1, a, G => expose m (a ∘ Fin.succ) (edge (a 0).1 (a 0).2 G)

theorem law (m : ℕ) (f : Graph V → ℝ) (G : Graph V) :
    avg (inputs V m) (fun a => f (expose m a G)) = H (raw V) f m G := by
  induction m generalizing G with
  | zero => simp [expose,H]
  | succ m ih =>
    have he (e : V × V) (a : Sample V m) :
        expose (m+1) (Fin.cons e a) G = expose m a (edge e.1 e.2 G) := by
      have h : (Fin.cons e a : Sample V (m+1)) ∘ Fin.succ = a := by ext <;> simp
      simp [expose,h]
    rw [inputs,cons_avg,H_step]
    unfold inputs at ih
    simp only [he,ih]
    change _ = avg (Probe.uniform V) (fun x => avg (Probe.uniform V)
      (fun y => H (raw V) f m (edge x y G)))
    rw [avg,Fintype.sum_prod_type]
    simp only [avg,Probe.uniform,Fintype.card_prod,Nat.cast_mul,mul_inv,mul_sum,mul_assoc]

variable {m k : ℕ}
omit [Fintype V] [Nontrivial V] in
theorem respects {a : Sample V m} {G : Graph V} {σ : V → Option (Fin k)}
    (h : proper G σ) (ht : ∀ i c, σ (a i).1 ≠ some c ∨ σ (a i).2 ≠ some c) :
    proper (expose m a G) σ := by
  induction m generalizing G with
  | zero => exact h
  | succ m ih =>
    rw [expose]
    exact ih ((proper_edge _ _ _ _).mpr ⟨h,ht 0⟩) (fun i => ht i.succ)

def conflicts (a : Sample V m) (σ : V → Fin k) :=
  univ.filter (fun i => σ (a i).1 = σ (a i).2)

omit [Nontrivial V] in
theorem repair {a : Sample V m} {σ : V → Fin k} {r : ℕ}
    (h : (conflicts a σ).card ≤ r) :
    win (Fin k) r (expose m a ∅) = 1 := by
  let U := (conflicts a σ).image (fun i => (a i).1)
  let τ (v : V) := if v ∈ U then none else some (σ v)
  have hu : gone τ = U := by ext; simp [gone,τ]
  have hp : proper (expose m a ∅) τ := by
    apply respects (by simp [proper])
    intro i c
    by_cases hi : (a i).1 ∈ U
    · exact Or.inl (by simp [τ,hi])
    by_cases hj : (a i).2 ∈ U
    · exact Or.inr (by simp [τ,hj])
    simp only [τ,hi,hj,ite_false,ne_eq,Option.some.injEq]
    by_contra! hn
    exact hi (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hn.1.trans hn.2.symm⟩,rfl⟩)
  have hc : (gone τ).card ≤ r := hu ▸ card_image_le.trans h
  have he := (energy_le (Fin k) (G := expose m a ∅) (j := r)).mpr ⟨τ,hc,hp⟩
  rw [win,Pi.sub_apply,Pi.one_apply,lost_eq,ite_eq_left he,sub_zero]

theorem supports (z : Sample V m → ℝ) {r : ℕ}
    (hp : ∀ a, z a ≠ 0 → ∃ σ : V → Fin k, (conflicts a σ).card ≤ r) :
    success (inputs V m).w z ≤ H (raw V) (win (Fin k) r) m ∅ := by
  rw [← law,success,avg]
  apply sum_le_sum
  intro a _
  split
  · exact mul_nonneg ((inputs V m).nonneg _) (win_low _ _ _)
  rename_i ha
  obtain ⟨σ,hσ⟩ := hp a ha
  exact le_of_eq (by rw [repair hσ,mul_one])
end Response.ER.Delay

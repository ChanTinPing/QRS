module

public import ZigzagTransTestRate
@[expose] public section
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {c j x f L : ℕ} {Z : Finset (Label n (c+1))} {Q : Finset (Block n)}
  {W : Block n} {η : ℝ}


open Filter Replica.Profile
variable {u a : ℕ → ℕ}

def UniformShort (n b : ℕ) (η : ℝ) := ∀ x j, Replica.Profile.admissible n b x j →
  ShortTest n x (b-1) j η

theorem uniform_short (h : Peak u a (4/3)) (ep : 0 < η) :
    ∀ᶠ i in atTop, UniformShort (u i) (a i) η := by
  by_contra hf
  rw [Filter.not_eventually,frequently_atTop] at hf
  unfold UniformShort at hf
  push Not at hf
  choose v hv x k hk hfail using hf
  have hit : Tendsto v atTop atTop := tendsto_atTop.2 (fun z =>
    (eventually_ge_atTop z).mono fun i hi => hi.trans (hv i))
  have h' := take_peak h hit
  have hB := down_one h'
  have hs : ∀ᶠ i in atTop, 9499*(u ∘ v) i ≤ 10000*x i ∧ x i ≤ (u ∘ v) i :=
    Eventually.of_forall fun i => (hk i).1
  have hK := number_order (K:=k) (X:=x) h' (Eventually.of_forall hk)
  have hx := (part_order hB hs).1
  obtain ⟨r,d,hr,hd,hd',g⟩ := subpeak hB hs
  have h0 := take_peak hB hr
  have h1 := take_order hx hr
  have h2 := new_base (x:=x ∘ r) (take_order hK hr) h0.large h1
  have h3 := new_base (x:=x ∘ r) (OrderAt.base h0.large) h0.large h1
  obtain ⟨i,hi⟩ := (short_test (t:=k ∘ r) (u:=(u ∘ v) ∘ r) g (by linarith) h2
    (Eventually.of_forall fun i => (hk (r i)).1.2) h3 ep).exists
  exact hfail (r i) hi
#print axioms uniform_short

end Response.Zigzag.Replica.FibreRepair.Transition
end

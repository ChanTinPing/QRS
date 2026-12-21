module

public import RegularPack
public import RegularDisjointCount
public import RegularShortCount
public import RegularShortCircuit
public import RegularBasePairing
@[expose] public section

/-! A one-circuit counting formula implies all joint binomial moments
for the uniform pairing. This includes the actual loop and parallel pair
counts, with no external probabilistic input. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit


variable {d : ℕ} (τ : (n : ℕ) → socket n d → socket n d)
  (hd : 0 < d)
  (pairs : ∀ᶠ n in admissible d, Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i)

include hd pairs in
theorem circuit_law {I : Type} [Fintype I] [DecidableEq I]
    (C : (n : ℕ) → Families I n d) (L : I → ℕ) (r : I → ℝ)
    (hl : ∀ i, 0 < L i) (hinj : Function.Injective L)
    (hc : ∀ n i, ∀ P ∈ C n i, Circuit P ∧ P.card = L i)
    (hf : ∀ n i, ∀ P ∈ C n i, ∀ e ∈ P,
      e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2))
    (count : ∀ n i (s : Finset (Fin n)),
      (((C n i).filter fun P => Disjoint (vertices P) s).card : ℝ) =
        fresh (L i) (n-s.card) * ((d:ℝ)^(L i) * r i)) :
    FactorialLimits (fun n (_ : Config d n) => (Fintype.card (Config d n) : ℝ)⁻¹)
      (fun n σ => occurrences (τ n) (C n) σ) r (admissible d) := by
  refine factorial_of_excess τ C hd pairs ?_ r ?_
  · refine Eventually.of_forall fun n e he hs => ?_
    have f (p) (hp : p ∈ bundle (C n)) :
        p.1.1 < p.2.1 ∨ (p.1.1 = p.2.1 ∧ p.1.2 < p.2.2) := by
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
      obtain ⟨P,hP,hE⟩ := mem_biUnion.mp hi
      exact hf n i P hP p hE
    have a := f e he
    have b := f _ hs
    simp only [Prod.fst_swap,Prod.snd_swap] at b
    omega
  · intro k
    refine ⟨totalSize L k,fun n => maximal (C n) L k,?_⟩
    have htop : admissible d ≤ atTop := inf_le_left
    filter_upwards [(eventually_ge_atTop (totalSize L k)).filter_mono htop] with n hn
    obtain ⟨a,b,c⟩ := maximal_shape C L k (hc n) hinj
    exact ⟨a,b,c,maximal_card (C n) L k r hl
      (fun i P hp => (hc n i P hp).1.balanced.trans (hc n i P hp).2) (count n) hn⟩

include hd pairs in
theorem short_factorials :
    FactorialLimits (fun n (_ : Config d n) => (Fintype.card (Config d n) : ℝ)⁻¹)
      (fun n σ => short (mate (τ n) σ))
      (fun i : Fin 2 => cycleRate ((d:ℝ)-1) i.val) (admissible d) := by
  have h := circuit_law τ hd pairs (fun n => shortPins n d)
    (fun i => i.val+1) (fun i => cycleRate ((d:ℝ)-1) i.val)
    (fun _ => Nat.succ_pos _) (fun x y h => Fin.ext (Nat.succ.inj h))
    (fun _ => short_circuit) (fun _ => short_forward) (fun _ => short_avoiding)
  intro s k
  refine (h s k).congr' ?_
  filter_upwards [pairs] with n hn
  exact sum_congr rfl fun σ _ => congrArg (_ * ·) (prod_congr rfl fun i _ =>
    by rw [short_occurrences _ _ hn.1])

include hd pairs in
theorem simple_probability :
    Tendsto (fun n => ∑ σ, restricted τ n σ) (admissible d)
      (𝓝 (exp (-(((d:ℝ)^2-1)/4)))) := by
  have h := joint_points _ _ (fun n σ => by positivity) _ (short_factorials τ hd pairs) 0
  have he : atom (fun i : Fin 2 => cycleRate ((d:ℝ)-1) i.val) 0 =
      exp (-(((d:ℝ)^2-1)/4)) := by
    simp [atom, Fin.prod_univ_two, poissonAtom, cycleRate, ← exp_add]
    ring_nf
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [pairs] with n hn
  refine sum_congr rfl fun σ _ => ?_
  have hi : Function.Involutive (mate (τ n) σ) := by
    intro i
    simp [mate, hn.1 _]
  have hf (i) : mate (τ n) σ i ≠ i := by
    intro e
    exact hn.2 (σ.symm i) (by simpa [mate] using congrArg σ.symm e)
  simp only [restricted,simpleWeight,simple_iff hi hf]

theorem uniform_simple_probability (d : ℕ) (h : 0 < d) :
    Tendsto (fun n => ∑ σ, restricted (basePairing d) n σ) (admissible d)
      (𝓝 (exp (-(((d:ℝ)^2-1)/4)))) :=
  simple_probability _ h (base_pairs d)

#print axioms short_factorials
#print axioms uniform_simple_probability
end Response.Regular.PairingLimit

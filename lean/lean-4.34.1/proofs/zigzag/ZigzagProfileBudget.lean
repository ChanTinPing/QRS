module

public import ZigzagProfileWindow
public import ZigzagRepairNextProfiles
@[expose] public section

/-! Uniform repair costs for all the retained lower-side families,
including either endpoint. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair
variable {u B M : ℕ → ℕ} {n b k m : ℕ} {a v : ℝ} {E : ℕ → ℝ}

def plenty {n : ℕ} (V : Block n) := 9499*n ≤ 10000*V.card

theorem plenty_of_batch {G : Graph n} {q : ℕ × ℕ} {T : Selection n b}
    (hm : 10000*m*(b+1) ≤ n) (ht : T ∈ batch G b m q) :
    plenty (left T.1 T.2) := by
  have he := (mem_menu (mem_batch.mp ht).1).2.2
  have hs : 20*T.1.card*b ≤ n := he.2.1
  have hu := (Nat.mul_le_mul_right (b+1) (Nat.mul_le_mul_left 10000 he.2.2.2.1)).trans hm
  rw [mul_assoc] at hs hu
  rw [plenty,sizes_of_batch ht,← (mem_batch.mp ht).2]
  simp only [sites,remnant,counts]
  omega

def Funded (G : Graph n) (b m : ℕ) (w ε : ℝ) :=
  ∀ k : ℕ, narrow n b k → ∀ q, (batch G b m q).Nonempty →
    Prepared G b m k q w false → Budget G b k plenty ε

theorem above_funded (h : Peak u B a) (ha : 1 ≤ a) (ha' : a < 4/3)
    (hm : ∀ᶠ i in atTop, (M i)^2 ≤ u i)
    (hv : max (a-1) (3/20) < v) (hv' : v < 1-a/2)
    (he : Tendsto E atTop (𝓝 0)) (hnn : ∀ᶠ i in atTop, 0 ≤ E i)
    (bad : ∀ i, Finset (Graph (u i))) (hb : rare bad)
    (hf : ∀ᶠ i in atTop, ∀ G : Graph (u i), G ∉ bad i →
      Funded G (B i) (M i) ((u i:ℝ)^v/2) (E i)) :
    Root.Above u B M a := by
  obtain ⟨d,hd,hd'⟩ := exists_between hv
  have ht := damageTail_interior (w:=v) h ha ha'.le hd
  let R (i : ℕ) := ⌊(u i:ℝ)^v⌋₊
  have hr : ∀ᶠ i in atTop, (R i:ℝ) ≤ (u i:ℝ)^v :=
    Eventually.of_forall fun _ => Nat.floor_le (by positivity)
  have hz := ((OrderAt.base h.large).power (d-v)).zero h.large (by linarith)
  have he' := (he.const_mul 4).add (hz.const_mul 4)
  rw [mul_zero,add_zero] at he'
  have hp : ∀ᶠ i in atTop, 0 ≤ 4*E i + 4*(u i:ℝ)^(d-v) :=
    hnn.mono fun _ hi => by positivity
  refine above_prepared h ha ha'.le hm (by linarith [(max_lt_iff.mp hv).2])
    hv' hr he' hp _ (hb.add ht) ?_
  filter_upwards [hf,h.big.eventually (eventually_ge_atTop 2)] with i hh hi G hg k hk q hq hprep
  rw [mem_union,not_or] at hg
  have hb' : 2 ≤ B i := by exact_mod_cast hi
  exact Budget.bound hb' (hh G hg.1 k hk q hq hprep)
    (Nat.lt_floor_add_one _).le (tailBound_good hg.2)

#print axioms above_funded
end Response.Zigzag.Replica.Profile

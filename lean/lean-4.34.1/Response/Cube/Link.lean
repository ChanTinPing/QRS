module

public import Response.Cube.Projection
@[expose] public section

noncomputable section
open Finset Filter
open scoped Classical
namespace Response.Cube
open _root_.Response.Cube.Ideal

/-- Finite, pointwise execution statements. There is no limiting
parameter or required success or tail probability in these inputs. -/
def PrefixRuns : Prop :=
  ∀ {d : ℕ} (hd : 4 ≤ d) {t : ℝ} (ht : 0 < t) (hi : t ≤ 1), t^3 ≤ 1/2 →
    ∀ {B : ℕ}, 6 ≤ (B:ℝ) → ∀ W : Finset (Edge d), 1 ≤ W.card → W.card ≤ 2 →
    let S := clockSampling d t ht.le hi
    ∃ P : Projection d, Runs (P.task hd ht hi B W.card) S (earlyGoal S t B W)
      (P.start ht hi) (query W) 0

def StarRuns : Prop :=
  ∀ {d : ℕ} (hd : 4 ≤ d) {t : ℝ} (ht : 0 < t) (hi : t ≤ 1), t^3 ≤ 1/2 →
    ∀ {B : ℕ}, 6 ≤ (B:ℝ) →
    let S := clockSampling d t ht.le hi
    ∀ (o : Vertex d) (I : Finset (Fin d)) T K Q,
      goodCell o I T K Q → 0 < mass S T →
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ({i,j} : Finset (Fin d)) ∉ Q → clean o I i j K →
        ∃ P : Projection d, Runs (P.task hd ht hi B 2) S (pairGoal S t B o I i j K Q)
          (P.start ht hi) (positiveCell T o i j) 0

theorem sizes_135 (d : ℕ) (hx : 32 ≤ base d) :
    (windowTime (exponent 135) d)^3 ≤ 1/2 ∧ 6 ≤ (work (base d):ℝ) := by
  have p : 1 ≤ base d := by linarith
  have u := (time_small (exponent_small 135) d).1
  have l : base d ≤ base d ^ 999 := by
    simpa using pow_le_pow_right₀ p (show (1:ℕ) ≤ 999 by decide)
  have t := u.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) (by linarith))
  refine ⟨(pow_le_of_le_one (time_pos _ _).le (time_small (exponent_small 135) d).2
    (by decide : 3 ≠ 0)).trans t,?_⟩
  have b : base d ≤ base d ^ 30 := by
    simpa using pow_le_pow_right₀ p (show (1:ℕ) ≤ 30 by decide)
  exact (show (6:ℝ) ≤ base d by linarith).trans (b.trans (Nat.le_ceil _))

theorem from_executions (early : PrefixRuns) (pairs : StarRuns) : JohnsonPinto := by
  apply from_constructions 135
  · filter_upwards [eventually_ge_atTop 4,
      base_tends.eventually (eventually_ge_atTop 32)] with d hd hx
    intro W h1 h2
    have ht := time_pos (exponent 135) d
    have hi := (time_small (exponent_small 135) d).2
    obtain ⟨small,large⟩ := sizes_135 d hx
    obtain ⟨P,r⟩ := early hd ht hi small large W h1 h2
    obtain ⟨q,v,a,b,paid,ok⟩ := P.translate hd ht hi small large h1 h2 r
    refine ⟨q,v,a,?_,paid,?_⟩
    · simpa only [workTail,Nat.cast_ofNat] using b
    intro ω e
    exact ⟨ok.1 ω e,fun h => by_contra fun n => ok.2.1 ω e n h⟩
  · intro K _
    filter_upwards [eventually_ge_atTop 4,
      base_tends.eventually (eventually_ge_atTop 32)] with d hd hx
    intro o I _ T J Q good pos i hi j hj ne fresh clean _ _
    have ht := time_pos (exponent 135) d
    have hu := (time_small (exponent_small 135) d).2
    obtain ⟨small,large⟩ := sizes_135 d hx
    obtain ⟨P,r⟩ := pairs hd ht hu small large o I T J Q good pos i hi j hj ne fresh clean
    obtain ⟨q,v,a,b,paid,ok⟩ := P.translate hd ht hu small large (by decide) (by decide) r
    refine ⟨q,v,a,?_,paid,fun ω a c => ok.1 ω ⟨a,c⟩,ok.2.2⟩
    simpa only [workTail,Nat.cast_ofNat] using b

end Response.Cube

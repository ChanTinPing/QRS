module

public import ERMixStar
@[expose] public section

/-! Exponential growth is closed under products. It implies absolute
summability against every Poisson law, without a degree cutoff. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} (hk : 2 ≤ k) (G : Chart.Grid k) (d : ℝ)

namespace OK

variable {G d} {f g : Sample G → ℝ}

theorem mono (hg : OK G g) (h : ∀ s, |f s| ≤ g s) : OK G f := by
  obtain ⟨a,ha,hh⟩ := hg
  exact ⟨a,ha,fun s => (h s).trans ((le_abs_self _).trans (hh s))⟩

theorem const (G : Chart.Grid k) (x : ℝ) : OK G (fun _ => x) := by
  refine ⟨1+|x|,by simp,fun s => ?_⟩
  rw [pow_succ]
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp)))

theorem prod (G : Chart.Grid k) (f : G.D × G.X → ℝ) : OK G (product G f) := by
  let a := 1+∑ z, |f z|
  have ha : 1 ≤ a := le_add_of_nonneg_right (sum_nonneg (fun _ _ => abs_nonneg _))
  refine ⟨a,ha,fun s => ?_⟩
  rw [product,abs_prod]
  have b (z) : |f z| ≤ a :=
    (single_le_sum (f:=fun y => |f y|) (fun _ _ => abs_nonneg _) (mem_univ z)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => b (s.2 i))).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin,pow_succ]
  exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans ha) _) ha

theorem mul (hf : OK G f) (hg : OK G g) : OK G (fun s => f s * g s) := by
  obtain ⟨a,ha,hh⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨a*b,one_le_mul_of_one_le_of_one_le ha hb,fun s => ?_⟩
  rw [abs_mul,mul_pow]
  exact mul_le_mul (hh s) (hg s) (abs_nonneg _) ((abs_nonneg _).trans (hh s))

theorem scale (hf : OK G f) (x : ℝ) : OK G (fun s => x * f s) := (const G x).mul hf

theorem div (hf : OK G f) (x : ℝ) : OK G (fun s => f s / x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (const G _)

theorem sq (hf : OK G f) : OK G (fun s => (f s)^2) := by
  simp only [pow_two]
  exact hf.mul hf

theorem add (hf : OK G f) (hg : OK G g) : OK G (fun s => f s + g s) := by
  obtain ⟨a,ha,hh⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  have an := zero_le_one.trans ha
  have bn := zero_le_one.trans hb
  refine ⟨a+b,ha.trans (le_add_of_nonneg_right bn),fun s => ?_⟩
  refine (abs_add_le _ _).trans ((add_le_add (hh s) (hg s)).trans ?_)
  rw [pow_succ,pow_succ,pow_succ,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ an (le_add_of_nonneg_right bn) _) an)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bn (le_add_of_nonneg_left an) _) bn)

theorem sub (hf : OK G f) (hg : OK G g) : OK G (fun s => f s - g s) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem sum {ι : Type} (B : Finset ι) {u : ι → Sample G → ℝ}
    (hu : ∀ i ∈ B, OK G (u i)) : OK G (fun s => ∑ i ∈ B, u i s) := by
  induction B using Finset.induction_on with
  | empty => simpa only [sum_empty] using const G 0
  | @insert a B ha ih =>
    simp only [sum_insert ha]
    exact (hu a (mem_insert_self _ _)).add (ih (fun i hi => hu i (mem_insert_of_mem hi)))

theorem summable (hf : OK G f) (hd : 0 ≤ d) :
    Summable (fun n : ℕ => poissonMass d n * avg (iid G.joint (Fin n)) (fun y => f ⟨n,y⟩)) := by
  obtain ⟨a,_,hh⟩ := hf
  refine Summable.of_norm_bounded ((poisson_pgf d a).summable.mul_right a) (fun n => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mass_nonneg hd n),mul_assoc,← pow_succ]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hd n)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg ((iid G.joint (Fin n)).nonneg _)]
  exact (Probe.mono (iid G.joint (Fin n)) (fun y => hh ⟨n,y⟩)).trans_eq (avg_const (iid G.joint (Fin n)) (a^(n+1)))

end OK
#print axioms OK.summable
end Response.ERLower.Mixed

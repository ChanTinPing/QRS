module

public import Response.Zigzag.Curve
public import Response.Zigzag.Proj
@[expose] public section
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Tilt
variable {n b : ℕ}

def near (b : ℕ) (r : ℝ) (G : Graph n) : Prop :=
  ∃ K, Bracket n b K ∧ |F b K G| ≤ r ∧ |(chi G:ℝ)-K| ≤ r

def exception (n b : ℕ) (r : ℝ) :=
  univ.filter (fun G : Graph n => ¬near b r G)

def Comparison (u b : ℕ → ℕ) : Prop :=
  ∃ v : ℝ, v < 1/2 ∧ Tendsto (fun i => fraction
    (exception (u i) (b i) ((u i:ℝ)^v))) atTop (𝓝 0)

def radius (n b : ℕ) (r w : ℝ) := r + (w+r)*slope n b

theorem invert (hn : 0 < n) (hb : 50 ≤ b) (hu : 4*b ≤ n) (a w r : ℝ) :
    prob n (fun x => x ∈ Set.Icc a (a+w)) ≤
      fraction (hits (F (n := n) b (project n b a)) univ (-(radius n b r w)) (2*radius n b r w)) +
        fraction (exception n b r) := by
  have hp (p : ℝ → Prop) :
      prob n p = fraction (univ.filter fun G : Graph n => p (chi G : ℝ)) := rfl
  rw [hp]
  have hfilt (p : Graph n → Prop) {G : Graph n} (hG : G ∈ univ.filter p) : p G :=
    (mem_filter.mp hG).2
  apply union_bound
  intro G hG
  by_cases he : near b r G
  · obtain ⟨K,hk,hf,hc⟩ := he
    obtain ⟨hl,hr⟩ := hfilt (fun H => (chi H : ℝ) ∈ Set.Icc a (a+w)) hG
    have hd : |project n b a-K| ≤ w+r := by
      apply (closer hk a).trans
      rw [abs_le] at hc ⊢
      constructor <;> linarith
    have hx := (lipschitz (bracket hn hb a) hk hu G).trans
      (mul_le_mul_of_nonneg_right hd (slope_nn _ _))
    rw [abs_le] at hf hx
    refine mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,?_,?_⟩))
    all_goals unfold radius; linarith
  exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,he⟩))
end Response.Zigzag.Tilt

module

public import Response.Regular.MixedProfile
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] [DecidableEq C] {k : ℝ}

def SharpMargins (r : Labels C → ℝ) (k : ℝ) : Prop :=
  (∀ i ∈ hardSet C, (1-1/10^20)/k ≤ ∑ j, r (i,j)) ∧
  (∀ j ∈ hardSet C, (1-1/10^20)/k ≤ ∑ i, r (i,j)) ∧
  (∀ i j, i ∈ hardSet C → j ∈ hardSet C → r (i,j) ≤ (1/10^21)/k)

theorem profile_of_ratios (a : Labels C) {r g : Labels C → ℝ} (hk : 0 < k)
    (nr : ∀ b, 0 ≤ r b) (ng : ∀ b, 0 ≤ g b) (m : SharpMargins r k)
    (rat : ∀ i ∈ alternatives a.1, ∀ j ∈ alternatives a.2,
      (1-1/10^17)*r (i,j) ≤ g (i,j) ∧ g (i,j) ≤ 128*r (i,j)) :
    MixedProfile a g r k := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have s := (Finset.mem_erase.mp hi).2
    unfold marginal
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simpa using retained_margin hk a.2 (r:=fun j => r (i,j)) (g:=fun j => g (i,j))
      (fun _ => nr _) (fun _ => ng _) (m.1 i s)
      (fun j hj => m.2.2 i j s hj) (fun j hj => (rat i hi j hj).1)
  · intro j hj
    have s := (Finset.mem_erase.mp hj).2
    unfold marginal
    rw [Fintype.sum_prod_type]
    simpa using retained_margin hk a.1 (r:=fun i => r (i,j)) (g:=fun i => g (i,j))
      (fun _ => nr _) (fun _ => ng _) (m.2.1 j s)
      (fun i hi => m.2.2 i j hi s) (fun i hi => (rat i hi j hj).1)
  · intro i hi j hj
    have b := m.2.2 i j (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hj).2
    refine (rat i hi j hj).2.trans ((mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤128)).trans ?_)
    rw [softH,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hk.le
    norm_num

theorem profile_wild {a : Labels C} {r g : Labels C → ℝ}
    (m : MixedProfile a g r (Fintype.card C)) (nr : ∀ b, 0 ≤ r b)
    (l : (∑ i, r (i,none)) ≤ (1/2+1/10^16)/Fintype.card C)
    (u : (∑ j, r (none,j)) ≤ (1/2+1/10^16)/Fintype.card C) :
    WildInputs a g :=
  ⟨⟨fun i => r (i,none),fun _ => nr _,l,m.1⟩,⟨fun j => r (none,j),fun _ => nr _,u,m.2.1⟩,m.2.2⟩

def LightMixed (r : Labels C → ℝ) (k : ℝ) :=
  (∀ i ∈ hardSet C, r (i,none) ≤ (1/10^7)/k) ∧
  (∀ j ∈ hardSet C, r (none,j) ≤ (1/10^7)/k)

theorem profile_regular {a : Labels C} {r g : Labels C → ℝ} (hk : 0 < k)
    (m : MixedProfile a g r k) (n : ∀ b, 0 ≤ g b) (unit : ∑ b, g b = 1)
    (l : LightMixed r k) :
    RegularInput a g ((1-1/1000000)/k) ((1/10^9)/k) := by
  have e : (1-1/1000000)/k + (1/10^7)/k ≤ (1-1/10^16)/k := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hk.le
  refine ⟨n,unit,?_,?_,?_⟩
  · intro i hi
    refine le_trans ?_ (m.1 i hi)
    linarith only [e,l.1 i (Finset.mem_erase.mp hi).2]
  · intro j hj
    refine le_trans ?_ (m.2.1 j hj)
    linarith only [e,l.2 j (Finset.mem_erase.mp hj).2]
  · intro i hi j hj
    exact (m.2.2 i hi j hj).trans (div_le_div_of_nonneg_right (by norm_num) hk.le)

end Response.Regular

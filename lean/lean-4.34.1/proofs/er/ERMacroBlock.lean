module

public import ERFactoryMargin
@[expose] public section

/-! A macro contains equally sized stars. Its public tag is the excess
degree and its physical slots are indexed independently of that tag. -/
noncomputable section
namespace Response.ERLower.Macro
open Finset Filter Response.ER Response.ER.Profile Response.ER.Probe Response.Regular
open scoped Classical Topology

def B (K : ℕ) := (K+1).factorial
abbrev W (K : ℕ) := Fin (2*B K)
abbrev Z (K : ℕ) := Fin (K+1)

def N (d : ℝ) (K i : ℕ) := ⌊(host i:ℝ)*d/(2*B K)⌋₊
def M (d : ℝ) (K i : ℕ) := N d K i * B K
abbrev I (d : ℝ) (K i : ℕ) := Fin (N d K i)

def slots (d : ℝ) (K i : ℕ) : I d K i × Slots (B K) ≃ Slots (M d K i) :=
  (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl Bool))

theorem B_pos (K : ℕ) : 0 < B K := Nat.factorial_pos _

def count {K : ℕ} (j : Z K) := 2*B K / (j.val+1)

theorem count_mul {K : ℕ} (j : Z K) : count j * (j.val+1) = 2*B K :=
  Nat.div_mul_cancel (dvd_mul_of_dvd_right
    (Nat.dvd_factorial (Nat.succ_pos _) (Nat.succ_le_of_lt j.isLt)) _)

def name {K : ℕ} (j : Z K) : Fin (count j) ↪ W K :=
  Fin.castLEEmb (Nat.div_le_self _ _)

def positions {K : ℕ} (j : Z K) : Slots (B K) ≃ Fin (count j) × Fin (j.val+1) :=
  Fintype.equivOfCardEq (by
    simp only [Slots,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,count_mul,mul_comm (B K)])

def block {K : ℕ} (j : Z K) : PairWord (W K) (B K) :=
  fun s => name j (positions j s).1

def blocks (d : ℝ) (K i : ℕ) (_ : I d K i) (j : Z K) : PairWord (W K) (B K) := block j

theorem degree_name {K : ℕ} (j : Z K) (a : Fin (count j)) :
    pairDegree (block j) (name j a) = j.val+1 := by
  rw [pairDegree,hist_sum,← (positions j).symm.sum_comp,Fintype.sum_prod_type]
  simp [block]

theorem degree_outside {K : ℕ} (j : Z K) (w : W K) (hw : w ∉ Set.range (name j)) :
    pairDegree (block j) w = 0 := by
  rw [pairDegree,hist_sum]
  exact sum_eq_zero fun s _ => ite_eq_right fun e => hw ⟨_,e⟩

theorem class_count {K : ℕ} (j : Z K) (a : ℕ) :
    histogram (pairDegree (block j)) (a+1) = if j.val = a then count j else 0 := by
  rw [hist_sum,← Fintype.sum_of_injective (name j) (name j).injective
    (fun _ => if j.val = a then 1 else 0) _ ?_ ?_]
  · by_cases h : j.val = a <;> simp [h]
  · intro w hw
    simp [degree_outside j w hw]
  · intro w
    simp [degree_name]

def normalizer (d : ℝ) (K : ℕ) := ∑ j : Z K, poissonMass d j.val

theorem normalizer_pos {d : ℝ} (hd : 0 < d) (K : ℕ) : 0 < normalizer d K :=
  sum_pos (fun _ _ => by unfold poissonMass; positivity) univ_nonempty

def tag {d : ℝ} (hd : 0 < d) (K : ℕ) : Probe.Law (Z K) where
  w j := poissonMass d j.val / normalizer d K
  nonneg _ := div_nonneg (by unfold poissonMass; positivity) (normalizer_pos hd K).le
  total := by rw [← sum_div]; exact div_self (normalizer_pos hd K).ne'

def q {d : ℝ} (hd : 0 < d) (K i : ℕ) (_ : I d K i) : Probe.Law (Z K) := tag hd K

#print axioms class_count
end Response.ERLower.Macro

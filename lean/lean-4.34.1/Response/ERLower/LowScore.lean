module

public import Response.ERLower.AvailableSecond
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

/-! A six-Lipschitz readout of many missing-colour opportunities.
A large input can veto only one colour. The remaining coordinates pay
their actual logarithmic-loss difference, not a multiplied worst cost. -/
open Finset Real Response.ER
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {k : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def clip (x : ℝ) := max 0 (min 1 x)
theorem clip_mem (x : ℝ) : clip x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clip_diff (x y : ℝ) : |clip x-clip y| ≤ |x-y| := by
  unfold clip
  calc
    _ ≤ |min 1 x-min 1 y| := by
      simpa [max_comm] using abs_max_sub_max_le_abs (min 1 x) (min 1 y) 0
    _ ≤ _ := by simpa using abs_min_sub_min_le_max (1:ℝ) x 1 y

def lossAtom (x : ℝ) := -log (1-x)

theorem lossAtom_diff {x y : ℝ} (hx : x ≤ 1/2) (hy : y ≤ 1/2) :
    |lossAtom x-lossAtom y| ≤ 2*|x-y| := by
  have go (x y : ℝ) (hx : x≤1/2) (hy : y≤1/2) (hxy : x≤y) :
      |lossAtom x-lossAtom y| ≤ 2*|x-y| := by
    have h₀ : 0 < 1-x := by linarith
    have h₁ : 0 < 1-y := by linarith
    have hr := log_le_sub_one_of_pos (div_pos h₀ h₁)
    rw [log_div h₀.ne' h₁.ne',show (1-x)/(1-y)-1=(y-x)/(1-y) by field_simp; ring] at hr
    have hm := log_le_log h₁ (by linarith : 1-y≤1-x)
    unfold lossAtom
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    have hbound : (y-x)/(1-y) ≤ 2 * -(x-y) := (div_le_iff₀ h₁).mpr (by
      nlinarith only [mul_nonneg (show 0≤y-x by linarith) (show 0≤1-2*y by linarith)])
    linarith only [hr,hbound]
  rcases le_total x y with h|h
  · exact go x y hx hy h
  · rw [abs_sub_comm (lossAtom x),abs_sub_comm x]
    exact go y x hy hx h

def veto (p : Letter k) : Finset (Fin k) := univ.filter fun a => 1/2 < p.p a
theorem veto_one (p : Letter k) : (veto p).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  by_contra h
  have he : p.p a + p.p b ≤ ∑ c,p.p c := by
    calc
      _ = ∑ c ∈ ({a,b}:Finset (Fin k)),p.p c := by simp [h]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun c _ _ => p.nn c)
  have h₁ := (mem_filter.mp ha).2
  have h₂ := (mem_filter.mp hb).2
  linarith [p.sub]

def missedScore (T : ℝ) (p : I → Letter k) (a : Fin k) :=
  if ∀ i, (p i).p a ≤ 1/2 then clip (T+1-∑ i,lossAtom ((p i).p a)) else 0

def readScore (T : ℝ) (p : I → Letter k) := ∑ a,missedScore T p a

omit [DecidableEq I] in
theorem missedScore_mem (T : ℝ) (p : I → Letter k) (a : Fin k) :
    missedScore T p a ∈ Set.Icc (0:ℝ) 1 := by
  unfold missedScore
  split
  · exact clip_mem _
  · exact ⟨le_rfl,zero_le_one⟩

theorem score_only (T : ℝ) (i : I) (p q : I → Letter k)
    (hEq : ∀ j, j≠i → p j=q j) (a : Fin k) (ha : a ∉ veto (p i) ∪ veto (q i)) :
    |missedScore T p a-missedScore T q a| ≤ 2*|(p i).p a-(q i).p a| := by
  have hp : (p i).p a≤1/2 := by
    apply le_of_not_gt
    intro h
    exact ha (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ a,h⟩)))
  have hq : (q i).p a≤1/2 := by
    apply le_of_not_gt
    intro h
    exact ha (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ a,h⟩)))
  have hTest : (∀ j,(p j).p a ≤ 1/2) ↔ ∀ j,(q j).p a ≤ 1/2 := by
    constructor <;> (intro h j; by_cases e:j=i; · subst j; assumption)
    · rw [← hEq j e]; exact h j
    · rw [hEq j e]; exact h j
  unfold missedScore
  by_cases hT : ∀ j,(p j).p a ≤ 1/2
  · rw [ite_eq_left hT,ite_eq_left (hTest.mp hT)]
    apply (clip_diff _ _).trans
    have hSum : (∑ j,lossAtom ((p j).p a))-(∑ j,lossAtom ((q j).p a)) =
        lossAtom ((p i).p a)-lossAtom ((q i).p a) := by
      rw [← sum_sub_distrib]
      apply sum_eq_single i <;> simp_all
    have hArg : (T+1-∑ j,lossAtom ((p j).p a))-(T+1-∑ j,lossAtom ((q j).p a)) =
        -(lossAtom ((p i).p a)-lossAtom ((q i).p a)) := by linarith only [hSum]
    rw [hArg,abs_neg]
    exact lossAtom_diff hp hq
  · rw [ite_eq_right hT,ite_eq_right (mt hTest.mpr hT),sub_self,abs_zero]
    positivity

theorem letter_l1 (p q : Letter k) : ∑ a,|(p.p a)-(q.p a)| ≤ 2 := by
  calc
    _ ≤ ∑ a,(p.p a + q.p a) := by
      apply sum_le_sum
      intro a _
      rw [abs_le]
      constructor <;> linarith [p.nn a,q.nn a]
    _ ≤ _ := by rw [sum_add_distrib]; linarith [p.sub,q.sub]

theorem readScore_osc (T : ℝ) (i : I) (p q : I → Letter k)
    (hEq : ∀ j, j≠i → p j=q j) :
    |readScore T p-readScore T q| ≤ 6 := by
  let B := veto (p i) ∪ veto (q i)
  have hb : B.card ≤ 2 := (card_union_le _ _).trans (by
    have h := veto_one (p i)
    have h' := veto_one (q i)
    omega)
  have h (a : Fin k) : |missedScore T p a-missedScore T q a| ≤
      2*|(p i).p a-(q i).p a|+(if a∈B then 1 else 0) := by
    by_cases ha : a ∈ B
    · rw [ite_eq_left ha]
      have h₁ := missedScore_mem T p a
      have h₂ := missedScore_mem T q a
      have hi : 2*|(p i).p a-(q i).p a| ≥ 0 := by positivity
      rw [abs_le]
      constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
    · simpa only [ite_eq_right ha,add_zero] using score_only T i p q hEq a ha
  unfold readScore
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun a _ => h a)).trans ?_)
  rw [sum_add_distrib,← mul_sum,Finset.sum_boole,filter_mem_eq_inter,univ_inter]
  have h' : (B.card:ℝ) ≤ 2 := by exact_mod_cast hb
  linarith only [letter_l1 (p i) (q i),h']

end Response.ERLower

#print axioms Response.ERLower.readScore_osc

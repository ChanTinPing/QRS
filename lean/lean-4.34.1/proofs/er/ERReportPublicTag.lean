module

public import ERBandRisk
public import Response.SATGraph.MacroMean
@[expose] public section

/-! Public degree plus designated within-star position on the original iid
inventory. The private word symbols need not be independent of the report. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Profile
open Response.SATGraph hiding Slots
open Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A] {d : ℝ} {n l k : ℕ}

def publicSlotEquiv (l n : ℕ) : Fin n × Slots (B l) ≃ Slots (n * B l) :=
  (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl Bool))

/-- The public label omits the star index and every hidden letter. -/
def publicSlotTag (x : Input l A k n) (u : Slots (n * B l)) : Σ j : Z l, Fin (j.val+1) :=
  let v := (publicSlotEquiv l n).symm u
  ⟨(x v.1).1, (positions (x v.1).1 v.2).2⟩

local instance [NeZero n] : NeZero (n * B l) := ⟨Nat.mul_ne_zero (NeZero.ne n) (B_pos l).ne'⟩

def tagFraction [NeZero n] (x : Input l A k n) (a : Σ j : Z l, Fin (j.val+1)) : ℝ :=
  avg (Probe.uniform (Slots (n * B l))) (fun u => if publicSlotTag x u = a then 1 else 0)

private theorem raw_count (j : Z l) (a : Σ j : Z l, Fin (j.val+1)) :
    (∑ u : Slots (B l), if (⟨j,(positions j u).2⟩ : Σ j : Z l, Fin (j.val+1)) = a
       then (1:ℝ) else 0) = if j = a.1 then (count j:ℝ) else 0 := by
  rcases a with ⟨r,ar⟩
  rw [← (positions j).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  by_cases h : j = r
  · subst r
    simp
  · simp [h]

def perMacroTag (a : Σ j : Z l, Fin (j.val+1)) (p : Z l × Tape l A k) : ℝ :=
  if p.1 = a.1 then ((a.1.val:ℝ)+1)⁻¹ else 0

omit [Fintype A] in
theorem tagFraction_macro [NeZero n] (x : Input l A k n) (a : Σ j : Z l, Fin (j.val+1)) :
    tagFraction x a = avg (Probe.uniform (Fin n)) (fun i => perMacroTag a (x i)) := by
  unfold tagFraction
  rw [show (avg (Probe.uniform (Slots (n * B l))) (fun u => if publicSlotTag x u = a then 1 else 0)) =
      ((Fintype.card (Slots (n * B l)):ℝ)⁻¹) *
        (∑ u : Slots (n * B l), if publicSlotTag x u = a then (1:ℝ) else 0) by
    simp only [avg,Probe.uniform,Finset.mul_sum]]
  rw [← (publicSlotEquiv l n).sum_comp, Fintype.sum_prod_type]
  have htag (i : Fin n) (u : Slots (B l)) :
      publicSlotTag x (publicSlotEquiv l n (i,u)) =
        ⟨(x i).1, (positions (x i).1 u).2⟩ := by
    unfold publicSlotTag
    rw [Equiv.symm_apply_apply]
  simp_rw [htag,raw_count]
  have hc (j : Z l) : (count j:ℝ) = (2*(B l:ℝ))*(((j.val:ℝ)+1)⁻¹) := by
    rw [← div_eq_mul_inv,eq_div_iff (by positivity)]
    exact_mod_cast count_mul j
  have he (i : Fin n) : (if (x i).1 = a.1 then (count (x i).1:ℝ) else 0) =
      (2*(B l:ℝ))*perMacroTag a (x i) := by
    unfold perMacroTag
    split
    next h => rw [← h,hc]
    next => simp
  simp_rw [he]
  rw [← Finset.mul_sum]
  simp only [avg,Probe.uniform,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat]
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  have hb : (B l : ℝ) ≠ 0 := by exact_mod_cast (B_pos l).ne'
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

theorem perMacroTag_mean (hd : 0 < d) (stars : Stars l A k) (a : Σ j : Z l, Fin (j.val+1)) :
    avg (joint hd (tapes stars)) (perMacroTag a) = (tag hd l).w a.1 / ((a.1.val:ℝ)+1) := by
  have h : avg (Macro.joint hd (tapes stars)) (perMacroTag a) =
      avg (tag hd l) (fun j => avg (tapes stars j) (fun v => perMacroTag a (j,v))) := by
    rw [avg,Fintype.sum_prod_type]
    simp only [Macro.joint,Response.ERLower.disintegration,avg,mul_sum,mul_assoc]
  rw [h]
  have row (j : Z l) :
      avg (tapes stars j) (fun v => perMacroTag a (j,v)) =
        (if j = a.1 then ((a.1.val:ℝ)+1)⁻¹ else 0) := by
    by_cases e : j = a.1 <;> simp [perMacroTag,e,avg_const]
  simp_rw [row]
  unfold avg
  rw [Finset.sum_eq_single a.1]
  · simp [div_eq_mul_inv]
  · intro j _ hj
    simp [hj]
  · exact fun h => (h (mem_univ _)).elim

theorem tagFrequency_inventory (hd : 0 < d) (stars : Stars l A k) [NeZero n]
    (a : Σ j : Z l, Fin (j.val+1)) :
    avg (inventory hd stars n) (fun x =>
      |tagFraction x a - (tag hd l).w a.1 / ((a.1.val:ℝ)+1)|) ≤ (√(n:ℝ))⁻¹ := by
  unfold inventory
  simp_rw [tagFraction_macro,← perMacroTag_mean hd stars a]
  rw [← one_div]
  apply Response.SATGraph.uniform_dev _ _ zero_le_one
  intro y
  unfold perMacroTag
  split
  · have ha : 0 ≤ (a.1.val:ℝ) := by positivity
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith only [ha])⟩
  · exact ⟨le_rfl,zero_le_one⟩

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.tagFraction_macro
#print axioms Response.ERLower.ReportFixed.tagFrequency_inventory

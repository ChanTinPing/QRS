module

public import CriticalQueryTrueResidualForestSliceRootBudget
public import CriticalQueryActualHistoryChernoff
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- The two exact posterior slices after different next labels can be
coupled by swapping those labels in the unexposed tail. -/
def forestTailSwap (T : Finset V) (x y : V) : Finset V :=
  if y∈T then insert x (T.erase y) else T

lemma forest_tail_swap_mem (U T : Finset V) (x y : V) (k : ℕ)
    (hx : x∈U) (hxy : x≠y) (hT : T∈(U.erase x).powersetCard k) :
    forestTailSwap T x y ∈ (U.erase y).powersetCard k := by
  obtain ⟨hSub,hK⟩ := mem_powersetCard.mp hT
  have hn : x∉T := fun h=>notMem_erase x U (hSub h)
  by_cases hy : y∈T
  · simp only [forestTailSwap,hy,ite_true]
    apply mem_powersetCard.mpr
    refine ⟨insert_subset (mem_erase.mpr ⟨hxy,hx⟩) (erase_subset_erase _ (hSub.trans (erase_subset _ _))),?_⟩
    rw [card_insert_of_notMem (fun hh=>hn (mem_of_mem_erase hh)),card_erase_of_mem hy,hK]
    have := card_pos.mpr ⟨y,hy⟩
    omega
  · simp only [forestTailSwap,hy,ite_false]
    exact mem_powersetCard.mpr ⟨fun z hz=>mem_erase.mpr ⟨fun he=>hy (he ▸ hz),
      mem_of_mem_erase (hSub hz)⟩,hK⟩

lemma forest_tail_swap_involutive (T : Finset V) (x y : V) (hx : x∉T) :
    forestTailSwap (forestTailSwap T x y) y x = T := by
  by_cases hy : y∈T
  · simp only [forestTailSwap,hy,ite_true,mem_insert_self,erase_insert
      (fun hh=>hx (mem_of_mem_erase hh)),insert_erase hy]
  · simp [forestTailSwap,hy,hx]

/-- For any exchange-Lipschitz score, the conditional next-label
predictions differ by at most the same single exchange bound. -/
theorem forest_slice_child_mean_oscillation (U : Finset V) (k : ℕ)
    (f : Finset V→ℝ) (L : ℝ) (hL : 0≤L)
    (hLip : ∀ T x y,T⊆U → x∈U → y∈U → x∉T → y∉T →
      |f (insert x T)-f (insert y T)|≤L)
    (x y : V) (hx : x∈U) (hy : y∈U) (hk : k≤U.card-1) :
    |sliceMean (U.erase x) k (fun T=>f (insert x T))-
      sliceMean (U.erase y) k (fun T=>f (insert y T))|≤L := by
  by_cases hxy : x=y
  · subst y
    simpa using hL
  let A := (U.erase x).powersetCard k
  let B := (U.erase y).powersetCard k
  have hC : A.card=B.card := by simp [A,B,card_erase_of_mem hx,card_erase_of_mem hy]
  have hPos : 0<(A.card:ℝ) := by
    unfold A
    rw [card_powersetCard,card_erase_of_mem hx]
    exact_mod_cast Nat.choose_pos hk
  have hSum : (∑ T∈A,f (insert y (forestTailSwap T x y)))=(∑ T∈B,f (insert y T)) := by
    apply sum_bij (fun T _=>forestTailSwap T x y)
    · exact fun T hT=>forest_tail_swap_mem U T x y k hx hxy hT
    · intro S hS T hT h
      have hSx : x∉S := fun hh=>notMem_erase x U ((mem_powersetCard.mp hS).1 hh)
      have hTx : x∉T := fun hh=>notMem_erase x U ((mem_powersetCard.mp hT).1 hh)
      simpa only [forest_tail_swap_involutive S x y hSx,forest_tail_swap_involutive T x y hTx]
        using congrArg (fun a=>forestTailSwap a y x) h
    · intro T hT
      have hTy : y∉T := fun hh=>notMem_erase y U ((mem_powersetCard.mp hT).1 hh)
      exact ⟨forestTailSwap T y x,forest_tail_swap_mem U T y x k hy (Ne.symm hxy) hT,
        forest_tail_swap_involutive T y x hTy⟩
    · intro T _
      rfl
  unfold sliceMean
  change |(∑ T∈A,f (insert x T))/(A.card:ℝ)-
    (∑ T∈B,f (insert y T))/(B.card:ℝ)|≤L
  rw [←hC,←hSum,←sub_div,←sum_sub_distrib,abs_div,abs_of_pos hPos]
  apply (div_le_iff₀ hPos).mpr
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_comm L (A.card:ℝ),←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro T hT
  have hTu : T⊆U := (mem_powersetCard.mp hT).1.trans (erase_subset _ _)
  have hTx : x∉T := fun hh=>notMem_erase x U ((mem_powersetCard.mp hT).1 hh)
  by_cases hTy : y∈T
  · have he : insert y (forestTailSwap T x y)=insert x T := by
      rw [forestTailSwap,ite_eq_left hTy,insert_comm,insert_erase hTy]
    simp [he,hL]
  · exact (by simpa only [forestTailSwap,ite_eq_right hTy] using hLip T x y hTu hx hy hTx hTy)

lemma forest_slice_mean_reveal (U : Finset V) (k : ℕ) (hk : k+1≤U.card)
    (f : Finset V→ℝ) :
    sliceMean U (k+1) f =
      (∑ v∈U,sliceMean (U.erase v) k (fun T=>f (insert v T)))/(U.card:ℝ) := by
  have h := forest_slice_sum_selected_roots U k hk (fun S _=>f S)
  have he : sliceMean U (k+1) (fun S=>∑ x∈S,f S)=
      sliceMean U (k+1) (fun S=>((k+1:ℕ):ℝ)*f S) := by
    unfold sliceMean
    congr 1
    apply sum_congr rfl
    intro S hS
    dsimp only
    rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp hS).2]
  rw [he,sliceMean_smul] at h
  have hK : (0:ℝ)<((k+1:ℕ):ℝ) := by positivity
  apply mul_left_cancel₀ hK.ne'
  simpa only [div_mul_eq_mul_div,mul_div_assoc] using h

lemma forest_slice_cond_mean_deviation (U : Finset V) (k : ℕ) (hk : k+1≤U.card)
    (f : Finset V→ℝ) (L : ℝ) (hL : 0≤L)
    (hLip : ∀ T x y,T⊆U → x∈U → y∈U → x∉T → y∉T →
      |f (insert x T)-f (insert y T)|≤L)
    (x : V) (hx : x∈U) :
    |sliceMean (U.erase x) k (fun T=>f (insert x T))-sliceMean U (k+1) f|≤L := by
  let μ := fun v=>sliceMean (U.erase v) k (fun T=>f (insert v T))
  have hN : (0:ℝ)<(U.card:ℝ) := by exact_mod_cast (by omega : 0<U.card)
  rw [forest_slice_mean_reveal U k hk f]
  change |μ x-(∑ y∈U,μ y)/(U.card:ℝ)|≤L
  have hEq : μ x-(∑ y∈U,μ y)/(U.card:ℝ)=(∑ v∈U,(μ x-μ v))/(U.card:ℝ) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    field_simp [hN.ne']
  rw [hEq,abs_div,abs_of_pos hN]
  apply (div_le_iff₀ hN).mpr
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_comm L (U.card:ℝ),←nsmul_eq_mul,←sum_const]
  exact sum_le_sum (fun v hv=>forest_slice_child_mean_oscillation U k f L hL hLip x v hx hv (by omega))

lemma forest_exp_quadratic (x : ℝ) (hx : |x|≤1) : Real.exp x≤1+x+x^2 := by
  have h := (abs_le.mp (Real.exp_bound hx (n:=2) (by norm_num))).2
  norm_num [sum_range_succ,sq_abs] at h
  nlinarith only [h,sq_nonneg x]

/-- Bounded-difference MGF for the real without-replacement slice; no
independent Bernoulli substitution is made. -/
theorem forest_slice_exchange_mgf (k : ℕ) (U : Finset V) (hk : k≤U.card)
    (f : Finset V→ℝ) (L θ : ℝ) (hL : 0≤L) (hθ : |θ| * L≤1)
    (hLip : ∀ T x y,T⊆U → x∈U → y∈U → x∉T → y∉T →
      |f (insert x T)-f (insert y T)|≤L) :
    sliceMean U k (fun S=>Real.exp (θ*(f S-sliceMean U k f))) ≤
      Real.exp ((k:ℝ)*(θ*L)^2) := by
  induction k generalizing U f with
  | zero => simp [sliceMean]
  | succ k ih =>
    have hN : (0:ℝ)<(U.card:ℝ) := by exact_mod_cast (by omega : 0<U.card)
    let μ := sliceMean U (k+1) f
    let child (v : V) := sliceMean (U.erase v) k (fun T=>f (insert v T))
    let a (v : V) := θ*(child v-μ)
    let K := Real.exp ((k:ℝ)*(θ*L)^2)
    have hChild (v : V) (hv : v∈U) :
        sliceMean (U.erase v) k (fun T=>Real.exp (θ*(f (insert v T)-μ)))≤K*Real.exp (a v) := by
      have hk' : k≤(U.erase v).card := by rw [card_erase_of_mem hv]; omega
      have hL' : ∀ (T : Finset V) x y,T⊆U.erase v → x∈U.erase v → y∈U.erase v →
          x∉T → y∉T → |f (insert v (insert x T))-f (insert v (insert y T))|≤L := by
        intro T x y ht hx hy hn hn'
        rw [insert_comm v x,insert_comm v y]
        exact hLip (insert v T) x y
          (insert_subset hv (ht.trans (erase_subset _ _))) (mem_of_mem_erase hx) (mem_of_mem_erase hy)
          (fun h=>(mem_insert.mp h).elim (mem_erase.mp hx).1 hn)
          (fun h=>(mem_insert.mp h).elim (mem_erase.mp hy).1 hn')
      have hi := ih (U.erase v) hk' (fun T=>f (insert v T)) hL'
      have he (T : Finset V) :
          Real.exp (θ*(f (insert v T)-μ))=Real.exp (a v)*Real.exp (θ*(f (insert v T)-child v)) := by
        rw [←Real.exp_add]
        congr 1
        unfold a
        ring
      simp only [he,sliceMean_smul]
      rw [mul_comm K]
      exact mul_le_mul_of_nonneg_left hi (Real.exp_nonneg _)
    have hA (v : V) (hv : v∈U) : |a v|≤|θ| * L := by
      exact (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
        (forest_slice_cond_mean_deviation U k hk f L hL hLip v hv) (abs_nonneg _))
    have hZero : ∑ v∈U,a v=0 := by
      have hμ : μ=(∑ v∈U,child v)/(U.card:ℝ) := forest_slice_mean_reveal U k hk f
      simp only [a,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
      rw [hμ]
      field_simp [hN.ne']
      simp
    have hExp (v : V) (hv : v∈U) : Real.exp (a v)≤1+a v+(θ*L)^2 := by
      have hh := forest_exp_quadratic (a v) ((hA v hv).trans hθ)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hA v hv) 2
      exact hh.trans (add_le_add_right (by simpa only [mul_pow,sq_abs] using hsq) _)
    have hAvg : (∑ v∈U,Real.exp (a v))/(U.card:ℝ)≤Real.exp ((θ*L)^2) := by
      apply (div_le_iff₀ hN).mpr
      calc
        _ ≤ ∑ v∈U,(1+a v+(θ*L)^2) := sum_le_sum hExp
        _ = (1+(θ*L)^2)*(U.card:ℝ) := by
          simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,hZero,add_zero]
          ring
        _ ≤ Real.exp ((θ*L)^2)*(U.card:ℝ) :=
          mul_le_mul_of_nonneg_right (by simpa only [add_comm] using Real.add_one_le_exp ((θ*L)^2)) hN.le
    have hOut :
        (∑ v∈U,sliceMean (U.erase v) k (fun T=>Real.exp (θ*(f (insert v T)-μ))))/(U.card:ℝ)≤
          K*((∑ v∈U,Real.exp (a v))/(U.card:ℝ)) := by
      rw [←mul_div_assoc,mul_sum]
      exact div_le_div_of_nonneg_right (sum_le_sum hChild) hN.le
    change sliceMean U (k+1) (fun T=>Real.exp (θ*(f T-μ)))≤_
    rw [forest_slice_mean_reveal U k hk]
    refine hOut.trans ((mul_le_mul_of_nonneg_left hAvg (Real.exp_nonneg _)).trans_eq ?_)
    rw [←Real.exp_add]
    push_cast
    congr 1
    ring

/-- Two-sided concentration under the genuine fixed-size sample law. -/
theorem forest_slice_exchange_tail (k : ℕ) (U : Finset V) (hk : k≤U.card)
    (f : Finset V→ℝ) (L θ r : ℝ) (hL : 0≤L) (hθ : 0≤θ) (hθL : θ*L≤1)
    (hLip : ∀ T x y,T⊆U → x∈U → y∈U → x∉T → y∉T →
      |f (insert x T)-f (insert y T)|≤L) :
    sliceMean U k (fun S=>if r≤|f S-sliceMean U k f| then 1 else 0) ≤
      2*Real.exp ((k:ℝ)*(θ*L)^2-θ*r) := by
  classical
  let g := fun S=>f S-sliceMean U k f
  let e := (k:ℝ)*(θ*L)^2
  have hRight : sliceMean U k (fun S=>if r≤g S then 1 else 0)≤Real.exp (e-θ*r) :=
    sliceMean_chernoff U k g r θ e hθ (forest_slice_exchange_mgf k U hk f L θ hL
      (by simpa [abs_of_nonneg hθ] using hθL) hLip)
  have hLeftM : sliceMean U k (fun S=>Real.exp (θ*(-g S)))≤Real.exp e := by
    have h := forest_slice_exchange_mgf k U hk f L (-θ) hL (by simpa [abs_of_nonneg hθ] using hθL) hLip
    simpa only [g,e,neg_mul,mul_neg,neg_sq] using h
  have hLeft : sliceMean U k (fun S=>if r≤-g S then 1 else 0)≤Real.exp (e-θ*r) :=
    sliceMean_chernoff U k (fun S=>-g S) r θ e hθ hLeftM
  calc
    _ ≤ sliceMean U k (fun S=>(if r≤g S then 1 else 0)+(if r≤-g S then 1 else 0)) := by
      apply sliceMean_mono
      intro S
      change (if r≤|g S| then 1 else 0)≤(if r≤g S then 1 else 0)+(if r≤-g S then 1 else 0)
      by_cases hg : 0≤g S
      · rw [abs_of_nonneg hg]
        split <;> split <;> linarith
      · rw [abs_of_neg (lt_of_not_ge hg)]
        split <;> split <;> linarith
    _ ≤ _ := by
      rw [sliceMean_add]
      exact (add_le_add hRight hLeft).trans_eq (by rw [two_mul])

end
end JSP960.CriticalQuery.FixedSample


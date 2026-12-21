module

public import CriticalQueryTrueResidualForestSliceAzuma
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestSliceVariance (U : Finset V) (k : ℕ) (f : Finset V→ℝ) : ℝ :=
  sliceMean U k (fun S=>(f S-sliceMean U k f)^2)

omit [DecidableEq V] in
theorem forest_slice_variance_expand (U : Finset V) (k : ℕ) (hk : k≤U.card) (f : Finset V→ℝ) :
    forestSliceVariance U k f = sliceMean U k (fun S=>(f S)^2) - (sliceMean U k f)^2 := by
  let μ := sliceMean U k f
  have h (S : Finset V) : (f S-μ)^2=(f S)^2+(-(2*μ))*f S+μ^2 := by ring
  unfold forestSliceVariance
  change sliceMean U k (fun S=>(f S-μ)^2)=_
  simp only [h,sliceMean_add,sliceMean_smul,sliceMean_const U k hk]
  change sliceMean U k (fun S=>(f S)^2)+(-(2*μ))*μ+μ^2=_
  ring

omit [DecidableEq V] in
theorem forest_slice_jensen_square (U : Finset V) (k : ℕ) (hk : k≤U.card)
    (f : Finset V→ℝ) :
    (sliceMean U k f)^2≤sliceMean U k (fun S=>(f S)^2) := by
  have h : 0≤forestSliceVariance U k f := by
    unfold forestSliceVariance sliceMean
    exact div_nonneg (sum_nonneg (fun _ _=>sq_nonneg _)) (Nat.cast_nonneg _)
  rw [forest_slice_variance_expand U k hk f] at h
  exact sub_nonneg.mp h

theorem forest_slice_tail_swap_mean (U : Finset V) (k : ℕ) (x y : V) (hx : x∈U) (hy : y∈U)
    (hxy : x≠y) (f : Finset V→ℝ) :
    sliceMean (U.erase x) k (fun T=>f (forestTailSwap T x y))=
      sliceMean (U.erase y) k f := by
  let A := (U.erase x).powersetCard k
  let B := (U.erase y).powersetCard k
  have hC : A.card=B.card := by simp [A,B,card_erase_of_mem hx,card_erase_of_mem hy]
  unfold sliceMean
  change (∑ T∈A,f (forestTailSwap T x y))/(A.card:ℝ)=(∑ T∈B,f T)/(B.card:ℝ)
  rw [hC]
  congr 1
  apply sum_bij (fun T _=>forestTailSwap T x y)
  · exact fun T hT=>forest_tail_swap_mem U T x y k hx hxy hT
  · intro S hS T hT h
    have hs : x∉S := fun hh=>not_mem_erase x U ((mem_powersetCard.mp hS).1 hh)
    have ht : x∉T := fun hh=>not_mem_erase x U ((mem_powersetCard.mp hT).1 hh)
    simpa only [forest_tail_swap_involutive S x y hs,forest_tail_swap_involutive T x y ht]
      using congrArg (fun a=>forestTailSwap a y x) h
  · intro T hT
    have ht : y∉T := fun hh=>not_mem_erase y U ((mem_powersetCard.mp hT).1 hh)
    exact ⟨forestTailSwap T y x,forest_tail_swap_mem U T y x k hy hxy.symm hT,
      forest_tail_swap_involutive T y x ht⟩
  · intro T _
    rfl

/-- Conditional means at two different first labels retain the paired
tail comparison even when a rare exceptional sample has unbounded
deterministic difference. The bad-budget costs are averaged in the
original two conditional slices. -/
theorem forest_slice_child_second_exception (U : Finset V) (k : ℕ) (hk : k+1≤U.card)
    (f bad : Finset V→ℝ) (L B : ℝ) (hL : 0≤L) (hB : 0≤B) (hbad : ∀ T,0≤bad T)
    (hLocal : ∀ T x y,T⊆U → T.card=k → x∈U → y∈U → x∉T → y∉T →
      (f (insert x T)-f (insert y T))^2≤L+B*(bad (insert x T)+bad (insert y T)))
    (x : V) (hx : x∈U) (y : V) (hy : y∈U) :
    let μ (v : V) := sliceMean (U.erase v) k (fun T=>f (insert v T))
    let p (v : V) := sliceMean (U.erase v) k (fun T=>bad (insert v T))
    (μ x-μ y)^2≤L+B*(p x+p y) := by
  let μ (v : V) := sliceMean (U.erase v) k (fun T=>f (insert v T))
  let p (v : V) := sliceMean (U.erase v) k (fun T=>bad (insert v T))
  have hP (v : V) : 0≤p v := by
    unfold p sliceMean
    exact div_nonneg (sum_nonneg (fun T _=>hbad _)) (Nat.cast_nonneg _)
  change (μ x-μ y)^2≤L+B*(p x+p y)
  by_cases hxy : x=y
  · subst y
    simpa only [sub_self,zero_pow (show 2≠0 by decide)] using add_nonneg hL
      (mul_nonneg hB (add_nonneg (hP x) (hP x)))
  have hkx : k≤(U.erase x).card := by rw [card_erase_of_mem hx]; omega
  have hμ : μ y=sliceMean (U.erase x) k (fun T=>f (insert y (forestTailSwap T x y))) :=
    (forest_slice_tail_swap_mean U k x y hx hy hxy (fun T=>f (insert y T))).symm
  have hp : p y=sliceMean (U.erase x) k (fun T=>bad (insert y (forestTailSwap T x y))) :=
    (forest_slice_tail_swap_mean U k x y hx hy hxy (fun T=>bad (insert y T))).symm
  rw [hμ,hp,show μ x=sliceMean (U.erase x) k (fun T=>f (insert x T)) from rfl,←sliceMean_sub]
  refine (forest_slice_jensen_square _ _ hkx _).trans ?_
  rw [show p x=sliceMean (U.erase x) k (fun T=>bad (insert x T)) from rfl,
    ←sliceMean_add,←sliceMean_smul,←sliceMean_const (U.erase x) k hkx L,←sliceMean_add]
  unfold sliceMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro T hT
  dsimp only
  obtain ⟨htu,hK⟩ := mem_powersetCard.mp hT
  have hTx : x∉T := fun h=>not_mem_erase x U (htu h)
  by_cases hTy : y∈T
  · rw [forestTailSwap,if_pos hTy,insert_comm y x,insert_erase hTy,sub_self]
    exact (by simpa only [zero_pow (show 2≠0 by decide)] using
      (add_nonneg hL (mul_nonneg hB (add_nonneg (hbad _) (hbad _)))))
  · rw [forestTailSwap,if_neg hTy]
    exact hLocal T x y (htu.trans (erase_subset _ _)) hK hx hy hTx hTy

omit [DecidableEq V] in
theorem forest_uniform_between_variance (U : Finset V) (hU : 0<(U.card:ℝ))
    (μ p : V→ℝ) (L B : ℝ)
    (hPair : ∀ x∈U,∀ y∈U,(μ x-μ y)^2≤L+B*(p x+p y)) :
    (∑ x∈U,(μ x)^2)/(U.card:ℝ)-((∑ x∈U,μ x)/(U.card:ℝ))^2 ≤
      L/2+B*((∑ x∈U,p x)/(U.card:ℝ)) := by
  let N := (U.card:ℝ)
  let M := ∑ x∈U,μ x
  let Q := ∑ x∈U,(μ x)^2
  let P := ∑ x∈U,p x
  have hDouble :
      (∑ x∈U,∑ y∈U,(μ x-μ y)^2)≤∑ x∈U,∑ y∈U,(L+B*(p x+p y)) :=
    sum_le_sum (fun x hx=>sum_le_sum (hPair x hx))
  have hSum : (∑ x∈U,∑ y∈U,(μ x-μ y)^2)=2*N*Q-2*M^2 := by
    simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,←sum_mul]
    change N*Q-(∑ i∈U,2*μ i)*M+N*Q=_
    rw [←mul_sum]
    ring
  have hR : (∑ x∈U,∑ y∈U,(L+B*(p x+p y)))=N^2*L+2*B*N*P := by
    have he (x y : V) : L+B*(p x+p y)=L+B*p x+B*p y := by ring
    have hi (x : V) : (∑ y∈U,(L+B*(p x+p y)))=N*L+(N*B)*p x+B*P := by
      simp only [he,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
      change N*L+N*(B*p x)+B*P=_
      ring
    rw [sum_congr rfl (fun x _=>hi x)]
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
    change N*(N*L)+(N*B)*P+N*(B*P)=_
    ring
  rw [hSum,hR] at hDouble
  change Q/N-(M/N)^2≤L/2+B*(P/N)
  have hM : (Q/N-(M/N)^2)*(2*N^2)=2*N*Q-2*M^2 := by field_simp [hU.ne']; ring
  have hP : (L/2+B*(P/N))*(2*N^2)=N^2*L+2*B*N*P := by field_simp [hU.ne']; ring
  rw [←hM,←hP] at hDouble
  exact le_of_mul_le_mul_right hDouble (mul_pos (by norm_num) (pow_pos hU _))

theorem forest_slice_total_variance (U : Finset V) (k : ℕ) (hk : k+1≤U.card)
    (f : Finset V→ℝ) :
    let g (v : V) (T : Finset V) := f (insert v T)
    let μ (v : V) := sliceMean (U.erase v) k (g v)
    forestSliceVariance U (k+1) f =
      (∑ v∈U,forestSliceVariance (U.erase v) k (g v))/(U.card:ℝ) +
        ((∑ v∈U,(μ v)^2)/(U.card:ℝ)-((∑ v∈U,μ v)/(U.card:ℝ))^2) := by
  let g (v : V) (T : Finset V) := f (insert v T)
  let μ (v : V) := sliceMean (U.erase v) k (g v)
  have hSum : (∑ v∈U,forestSliceVariance (U.erase v) k (g v))=
      (∑ v∈U,sliceMean (U.erase v) k (fun T=>(g v T)^2))-(∑ v∈U,(μ v)^2) := by
    rw [←sum_sub_distrib]
    exact sum_congr rfl (fun v hv=>forest_slice_variance_expand _ _ (by
      rw [card_erase_of_mem hv]; omega) _)
  change forestSliceVariance U (k+1) f = _/(U.card:ℝ)+
    ((∑ v∈U,(μ v)^2)/(U.card:ℝ)-((∑ v∈U,μ v)/(U.card:ℝ))^2)
  rw [forest_slice_variance_expand U (k+1) hk f,hSum,
    forest_slice_mean_reveal U k hk f,
    forest_slice_mean_reveal U k hk (fun T=>(f T)^2),sub_div]
  ring

/-- A slice Efron-Stein bound robust to exceptional samples. It only
requires a good-to-good exchange bound on the original full slice;
conditional intermediate rosters do not have to satisfy a uniform
degree corridor or a common rare-event probability. -/
theorem forest_fixed_slice_variance_exception (k : ℕ) (U : Finset V) (hk : k≤U.card)
    (f bad : Finset V→ℝ) (L B : ℝ) (hL : 0≤L) (hB : 0≤B) (hbad : ∀ T,0≤bad T)
    (hLocal : ∀ T x y,T⊆U → T.card+1=k → x∈U → y∈U → x∉T → y∉T →
      (f (insert x T)-f (insert y T))^2≤L+B*(bad (insert x T)+bad (insert y T))) :
    forestSliceVariance U k f ≤ (k:ℝ)*(L/2+B*sliceMean U k bad) := by
  induction k generalizing U f bad with
  | zero => simp [forestSliceVariance,sliceMean]
  | succ k ih =>
    let g (v : V) (T : Finset V) := f (insert v T)
    let μ (v : V) := sliceMean (U.erase v) k (g v)
    let p (v : V) := sliceMean (U.erase v) k (fun T=>bad (insert v T))
    let N := (U.card:ℝ)
    have hN : (0:ℝ)<(U.card:ℝ) := by exact_mod_cast (by omega : 0<U.card)
    have hChild (v : V) (hv : v∈U) : forestSliceVariance (U.erase v) k (g v)≤
        (k:ℝ)*(L/2+B*p v) := by
      have hk' : k≤(U.erase v).card := by rw [card_erase_of_mem hv]; omega
      exact ih (U.erase v) hk' (g v) (fun T=>bad (insert v T)) (fun T=>hbad _) (by
        intro T x y hT hc hx hy hnx hny
        have hTv : v∉T := fun h=>not_mem_erase _ _ (hT h)
        dsimp [g]
        rw [insert_comm v x,insert_comm v y]
        exact hLocal (insert v T) x y (insert_subset hv (hT.trans (erase_subset _ _)))
          (by rw [card_insert_of_not_mem hTv,hc]) (mem_of_mem_erase hx) (mem_of_mem_erase hy)
          (fun h=>(mem_insert.mp h).elim (mem_erase.mp hx).1 hnx)
          (fun h=>(mem_insert.mp h).elim (mem_erase.mp hy).1 hny))
    have hPair (x : V) (hx : x∈U) (y : V) (hy : y∈U) :
        (μ x-μ y)^2≤L+B*(p x+p y) :=
      forest_slice_child_second_exception U k hk f bad L B hL hB hbad
        (fun T a b hT hK=>hLocal T a b hT (by omega)) x hx y hy
    have hBetween := forest_uniform_between_variance U hN μ p L B hPair
    have hWithin : (∑ v∈U,forestSliceVariance (U.erase v) k (g v))/(U.card:ℝ)≤
        (k:ℝ)*(L/2+B*((∑ v∈U,p v)/(U.card:ℝ))) := by
      calc
        _ ≤ (∑ v∈U,(k:ℝ)*(L/2+B*p v))/(U.card:ℝ) :=
          div_le_div_of_nonneg_right (sum_le_sum hChild) hN.le
        _ = _ := by
          rw [←mul_sum,mul_div_assoc]
          congr 1
          rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,add_div,mul_div_assoc]
          field_simp [hN.ne']
          ring
    rw [forest_slice_total_variance U k hk f]
    have hP : (∑ v∈U,p v)/(U.card:ℝ)=sliceMean U (k+1) bad :=
      (forest_slice_mean_reveal U k hk bad).symm
    exact (add_le_add hWithin hBetween).trans_eq (by rw [hP]; push_cast; ring)

end
end JSP960.CriticalQuery.FixedSample


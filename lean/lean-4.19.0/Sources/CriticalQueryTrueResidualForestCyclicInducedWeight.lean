module

public import CriticalQueryTrueResidualForestCyclicChordFixedPair
public import CriticalQueryTrueResidualForestCyclicInjectiveWeight
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestCyclicChordMass {n : ℕ} [NeZero n]
    (G : SimpleGraph V) (P : V→V→ℝ) (i j : Fin n) : ℝ :=
  ∑ g : (Fin n→V),if G.Adj (g i) (g j) then forestCyclicTapeWeight P g else 0

omit [DecidableEq V] in
theorem forest_cyclic_chord_rotation
    {n : ℕ} [NeZero n] (G : SimpleGraph V) (P : V→V→ℝ) (i j : Fin n) :
    forestCyclicChordMass G P i j=forestCyclicChordMass G P 0 (j-i) := by
  unfold forestCyclicChordMass
  refine (Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ : Fin n=>V) (Equiv.addRight (-i))) _ _ ?_)
  intro g
  have he : (j-i)+i=j := sub_add_cancel _ _
  have hfun : (Equiv.piCongrLeft' (fun _ : Fin n=>V) (Equiv.addRight (-i))) g=fun c=>g (c+i) := by
    simp [Equiv.piCongrLeft',Equiv.addRight]
  rw [hfun]
  dsimp only
  simp only [zero_add,he,forest_cyclic_tape_rotation]

omit [DecidableEq V] in
theorem forest_cyclic_chord_symm
    {n : ℕ} [NeZero n] (G : SimpleGraph V) (P : V→V→ℝ) (i j : Fin n) :
    forestCyclicChordMass G P i j=forestCyclicChordMass G P j i := by
  unfold forestCyclicChordMass
  apply sum_congr rfl
  intro g _
  by_cases h : G.Adj (g i) (g j)
  · rw [ite_eq_left h,ite_eq_left h.symm]
  · rw [ite_eq_right h,ite_eq_right (fun h'=>h h'.symm)]

def forestTapeNonadjacent {n : ℕ} [NeZero n] (i j : Fin n) : Prop :=
  i≠j ∧ i+1≠j ∧ j+1≠i

omit [DecidableEq V] in
theorem forest_cyclic_chord_union_bound
    {n : ℕ} [NeZero n] (G : SimpleGraph V) (P : V→V→ℝ)
    (hP : ∀ x y,0≤P x y) (R : ℝ) (hR : 0≤R)
    (h : ∀ i j : Fin n,forestTapeNonadjacent i j → forestCyclicChordMass G P i j≤R) :
    (∑ g : (Fin n→V),if ∃ i j,forestTapeNonadjacent i j ∧ G.Adj (g i) (g j)
      then forestCyclicTapeWeight P g else 0)≤(n:ℝ)^2*R := by
  classical
  let F := fun (g : Fin n→V) (i j : Fin n)=>
    if forestTapeNonadjacent i j ∧ G.Adj (g i) (g j) then forestCyclicTapeWeight P g else 0
  have hn (g : Fin n→V) : 0≤forestCyclicTapeWeight P g :=
    prod_nonneg (fun i _=>hP _ _)
  have hFn (g : Fin n→V) (i j : Fin n) : 0≤F g i j := by
    unfold F; split
    · exact hn g
    · exact le_rfl
  calc
    _ ≤ ∑ g : (Fin n→V),∑ i,∑ j,F g i j := by
      apply sum_le_sum
      intro g _
      by_cases hg : ∃ i j,forestTapeNonadjacent i j ∧ G.Adj (g i) (g j)
      · rw [ite_eq_left hg]
        obtain ⟨i,j,hij⟩ := hg
        calc
          _ = F g i j := by unfold F; rw [ite_eq_left hij]
          _ ≤ ∑ j,F g i j := single_le_sum (fun j _=>hFn g i j) (mem_univ j)
          _ ≤ _ := single_le_sum (fun i _=>sum_nonneg (fun j _=>hFn g i j)) (mem_univ i)
      · rw [ite_eq_right hg]
        exact sum_nonneg (fun i _=>sum_nonneg (fun j _=>hFn g i j))
    _ = ∑ i : Fin n,∑ j : Fin n,∑ g : (Fin n→V),F g i j := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ ≤ ∑ _i : Fin n,∑ _j : Fin n,R := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      by_cases hij : forestTapeNonadjacent i j
      · have he : (∑ g : (Fin n→V),F g i j)=forestCyclicChordMass G P i j := by
          unfold forestCyclicChordMass
          apply sum_congr rfl
          intro g _
          unfold F
          by_cases heq : G.Adj (g i) (g j)
          · rw [ite_eq_left ⟨hij,heq⟩,ite_eq_left heq]
          · rw [ite_eq_right (fun ht=>heq ht.2),ite_eq_right heq]
        exact he.trans_le (h i j hij)
      · have he : (∑ g : (Fin n→V),F g i j)=0 := sum_eq_zero (by
          intro g _
          unfold F
          rw [ite_eq_right (fun ht=>hij ht.1)])
        rwa [he]
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

omit [DecidableEq V] in
theorem forest_cyclic_chord_per_pair
    {n : ℕ} [NeZero n] (G : SimpleGraph V) (P : V→V→ℝ) (w : V→ℝ) (b c δ R : ℝ)
    (hb : 0≤b) (hc : 0≤c) (hδ : 0≤δ) (hδ1 : δ≤1) (hR : 0≤R)
    (hP : ∀ x y,0≤P x y) (hCap : ∀ x y,P x y≤b) (hRow : ∀ x,∑ y,P x y=1)
    (hCD : ∀ x y,x≠y → (∑ z,if G.Adj y z then P x z else 0)≤c)
    (hStat : ∀ y,∑ x,w x*P x y=w y)
    (hw : ∀ x,0<w x) (hwt : ∑ x,w x=1) (hwR : ∀ x y,w x/w y≤R)
    (hL2 : ∀ f : V→ℝ,(∑ x,w x*(forestKernelApply univ (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x,w x*(f x)^2))
    (i j : Fin n) (hij : forestTapeNonadjacent i j) :
    forestCyclicChordMass G P i j≤(b+c)*(1+(Fintype.card V:ℝ)*Real.sqrt (δ^(n/2)*R)) := by
  classical
  rw [forest_cyclic_chord_rotation]
  let t := j-i
  change forestCyclicChordMass G P 0 t≤_
  obtain ⟨hn0,hn1,hn2⟩ := hij
  have htAdd : t+i=j := sub_add_cancel _ _
  have ht0 : t≠0 := by
    intro h
    rw [h,zero_add] at htAdd
    exact hn0 htAdd
  have ht1 : t≠1 := by
    intro h
    rw [h,add_comm] at htAdd
    exact hn1 htAdd
  have ht2 : t+1≠0 := by
    intro h
    have hh : (t+1)+i=j+1 := by rw [add_right_comm,htAdd]
    rw [h,zero_add] at hh
    exact hn2 hh.symm
  have hta : 2≤t.val := by
    by_contra h
    have h0 : t.val≠0 := fun hz=>ht0 (Fin.ext (by simpa using hz))
    have hOne : t.val≠1 := by
      intro hz
      apply ht1
      apply Fin.ext
      rw [Fin.val_one',Nat.mod_eq_of_lt (by have := t.isLt; omega),hz]
    omega
  have hLt := t.isLt
  generalize ha : t.val=a at hta hLt
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hLt.le
  have hk2 : 2≤k := by
    by_contra h
    have hkOne : k=1 := by omega
    apply ht2
    apply Fin.ext
    rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,ha,Fin.val_zero]
    rw [show a+1=n by omega,Nat.mod_self]
  have : NeZero a := ⟨by omega⟩
  have : NeZero k := ⟨by omega⟩
  subst n
  have he : t=Fin.natAdd a (0 : Fin k) := by apply Fin.ext; simpa using ha
  rw [he]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hta
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hk2
  have hB := forest_arc_chord_bilinear_budget G P w b c δ R hc hδ hP hCap hRow hCD hStat hw hwt hwR hL2
  by_cases hl : s≤l
  · have he := forest_chord_cycle_fixed_pair G P w b c δ R hc hδ hP hCap hRow hCD hStat hw hwt hwR hL2 s (l+1)
    refine he.trans ?_
    rw [show l+1+1=l+2 by rfl]
    apply mul_le_mul_of_nonneg_left _ (add_nonneg hb hc)
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ hδ1 (by omega)) hR
  · let F := fun x y=>if G.Adj x y then (1:ℝ) else 0
    have he := forest_cyclic_weighted_chord_exact P F (s+1) (l+1)
    have he' :
        forestCyclicChordMass G P 0 (Fin.natAdd (s+2) (0 : Fin (l+2)))=
          ∑ g : (Fin ((s+2)+(l+2))→V),F (g 0) (g (Fin.natAdd (s+2) (0 : Fin (l+2))))*
            forestCyclicTapeWeight P g := by
      unfold forestCyclicChordMass
      apply sum_congr rfl
      intro g _
      unfold F
      split <;> simp
    rw [he',he]
    unfold F
    rw [sum_comm]
    have hs (x y : V) :
       ((if G.Adj y x then (1:ℝ) else 0)*forestKernelIterate univ P (forestPointAtom x) (s+2) y)*
         forestKernelIterate univ P (forestPointAtom y) (l+2) x =
       (if G.Adj x y then forestKernelIterate univ P (forestPointAtom y) (l+2) x else 0)*
         forestKernelIterate univ P (forestPointAtom x) (s+2) y := by
      by_cases hxy : G.Adj x y
      · rw [ite_eq_left hxy,ite_eq_left hxy.symm,one_mul,mul_comm]
      · have hn : ¬G.Adj y x := fun hyx=>hxy hyx.symm
        simp only [ite_eq_right hxy,ite_eq_right hn,zero_mul]
    simp_rw [hs]
    refine (hB l (s+2)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (add_nonneg hb hc)
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ hδ1 (by omega)) hR

def forestInducedTape {n : ℕ} [NeZero n] (G : SimpleGraph V) (g : Fin n→V) : Prop :=
  Function.Injective g ∧ ¬∃ i j,forestTapeNonadjacent i j ∧ G.Adj (g i) (g j)

theorem forest_induced_cyclic_weight_estimate
    (G : SimpleGraph V) (P : V→V→ℝ) (w : V→ℝ) (b c δ R : ℝ)
    (hb : 0≤b) (hc : 0≤c) (hδ : 0≤δ) (hδ1 : δ≤1) (hR : 0≤R)
    (hP : ∀ x y,0≤P x y) (hCap : ∀ x y,P x y≤b) (hRow : ∀ x,∑ y,P x y=1)
    (hCD : ∀ x y,x≠y → (∑ z,if G.Adj y z then P x z else 0)≤c)
    (hStat : ∀ y,∑ x,w x*P x y=w y)
    (hw : ∀ x,0<w x) (hwt : ∑ x,w x=1) (hwR : ∀ x y,w x/w y≤R)
    (hL2 : ∀ f : V→ℝ,(∑ x,w x*(forestKernelApply univ (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x,w x*(f x)^2)) (m : ℕ) :
    let n := m+1
    |(∑ g : (Fin n→V),if forestInducedTape G g then forestCyclicTapeWeight P g else 0)-1|≤
      (Fintype.card V:ℝ)*Real.sqrt (δ^n)+
      (n:ℝ)^2*(b*(1+(Fintype.card V:ℝ)*Real.sqrt (δ^(n/2))))+
      (n:ℝ)^2*((b+c)*(1+(Fintype.card V:ℝ)*Real.sqrt (δ^(n/2)*R))) := by
  classical
  dsimp only
  let C := fun (g : Fin (m+1)→V)=>∃ i j,forestTapeNonadjacent i j ∧ G.Adj (g i) (g j)
  let A := ∑ g : (Fin (m+1)→V),if forestInducedTape G g then forestCyclicTapeWeight P g else 0
  let B := ∑ g : (Fin (m+1)→V),if Function.Injective g ∧ C g then forestCyclicTapeWeight P g else 0
  have hPos (g : Fin (m+1)→V) : 0≤forestCyclicTapeWeight P g :=
    prod_nonneg (fun i _=>hP _ _)
  have hB0 : 0≤B := sum_nonneg (fun g _=>by split <;> first | exact hPos g | exact le_rfl)
  have hB : B≤∑ g : (Fin (m+1)→V),if C g then forestCyclicTapeWeight P g else 0 := by
    unfold B
    apply sum_le_sum
    intro g _
    by_cases hg : Function.Injective g ∧ C g
    · rw [ite_eq_left hg,ite_eq_left hg.2]
    · rw [ite_eq_right hg]
      split <;> first | exact hPos g | exact le_rfl
  have hI := forest_injective_cycle_weight_estimate P w b δ hδ hδ1 hb hP hCap hRow hStat hw hwt hL2 m
  have hC := forest_cyclic_chord_union_bound (n:=m+1) G P hP _ (by positivity)
    (forest_cyclic_chord_per_pair G P w b c δ R hb hc hδ hδ1 hR hP hCap hRow hCD hStat hw hwt hwR hL2)
  have hAB : (∑ g : (Fin (m+1)→V),if Function.Injective g then forestCyclicTapeWeight P g else 0)=A+B := by
    unfold A B forestInducedTape
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro g _
    dsimp [C]
    by_cases hi : Function.Injective g <;>
        by_cases hc : ∃ i j,forestTapeNonadjacent i j ∧ G.Adj (g i) (g j) <;> simp [hi,hc]
  rw [hAB] at hI
  change |A-1|≤_
  rw [show A-1=(A+B-1)+(-B) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_of_nonneg hB0]
  exact add_le_add hI (hB.trans hC)

end
end JSP960.CriticalQuery.FixedSample


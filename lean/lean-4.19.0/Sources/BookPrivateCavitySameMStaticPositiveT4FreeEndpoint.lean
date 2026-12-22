module

public import BookPrivateCavitySameMStaticPositiveT4FreeConcentration
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CriticalQuery.FixedSample JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw Reservoir
open scoped BigOperators Topology Classical
noncomputable section

theorem t4_book_total_relabel {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : V→V→Bool) (B : W→W→Bool) (e : V≃W) (h : ∀ x y,A x y=B (e x) (e y)) (r : ℕ) :
    t4BookTotal A r=t4BookTotal B r := by
  unfold t4BookTotal
  let E : ((Bool⊕Fin r)↪V) ≃ ((Bool⊕Fin r)↪W) := Equiv.embeddingCongr (Equiv.refl _) e
  rw [←E.sum_comp]
  apply sum_congr rfl
  intro f _
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [t4BookQuery,h,E,Equiv.embeddingCongr]

theorem t4_carrier_book_total {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ)
    (a : ActualRank (physicalCompleteOffers (Fintype.card V+2))) :
    t4BookTotal (physicalStaticRankCarrier V a).1 r=t4BookTotal (t4FinAdj (Fintype.card V+2) a) r := by
  let e := staticCarrierRelabel V
  apply t4_book_total_relabel _ _ e
  intro x y
  change finiteTerminalGraphBool e _ x y=t4FinAdj _ a (e x) (e y)
  unfold t4FinAdj finiteTerminalGraphBool
  rfl

theorem t4_free_gate_on_three_books {V : Type*} [Fintype V] [DecidableEq V]
    (A : V→V→Bool) (h0 : ∀ x,A x x=false) (hV : 20000≤Fintype.card V)
    (h1 : |t4BookTotal A 1/(Fintype.card V:ℝ)^2-(1/2:ℝ)|≤1/2000)
    (h2 : |t4BookTotal A 2/(Fintype.card V:ℝ)^2-(1/4:ℝ)|≤1/2000)
    (h3 : |t4BookTotal A 3/(Fintype.card V:ℝ)^2-(1/8:ℝ)|≤1/2000) :
    (3003/10000:ℝ)*(Fintype.card V:ℝ)^2≤((freeFullSites A).card:ℝ) := by
  let N : ℝ := Fintype.card V
  have hN : 20000≤N := by dsimp [N]; exact_mod_cast hV
  have hN0 : 0<N := by linarith
  have hNp : 0<N^2 := by positivity
  have h1' : t4BookTotal A 1≤(1/2+1/2000:ℝ)*N^2 :=
    (div_le_iff₀ hNp).mp (by linarith only [(abs_le.mp h1).2])
  have h2' : (1/4-1/2000:ℝ)*N^2≤t4BookTotal A 2 :=
    (le_div_iff₀ hNp).mp (by linarith only [(abs_le.mp h2).1])
  have h3' : t4BookTotal A 3≤(1/8+1/2000:ℝ)*N^2 :=
    (div_le_iff₀ hNp).mp (by linarith only [(abs_le.mp h3).2])
  have hB := t4_free_bonferroni_count A h0
  change N*(N-1)-t4BookTotal A 1+t4BookTotal A 2/2-t4BookTotal A 3/6≤_
    at hB
  have hSmall : N≤N^2/20000 := by nlinarith only [mul_le_mul_of_nonneg_right hN hN0.le]
  change (3003/10000:ℝ)*N^2≤_
  nlinarith only [h1',h2',h3',hB,hSmall,hNp]

def t4ActualFreeBad {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : StaticParityGraphType V k) : Bool :=
  decide (((freeFullSites G.1).card:ℝ)<(3003/10000:ℝ)*(Fintype.card V:ℝ)^2)

theorem t4_carrier_free_bad_requires_book_rough {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 20000≤Fintype.card V) (a : ActualRank (physicalCompleteOffers (Fintype.card V+2))) :
    t4ActualFreeBad (physicalStaticRankCarrier V a)=true →
      t4BookRough 1 (Fintype.card V+2) a=true ∨
      t4BookRough 2 (Fintype.card V+2) a=true ∨ t4BookRough 3 (Fintype.card V+2) a=true := by
  let n := Fintype.card V+2
  let G := physicalStaticRankCarrier V a
  have hC : Fintype.card (V⊕Bool)=n := by simp [n,Fintype.card_sum]
  intro hB
  by_contra h
  push Not at h
  have hh (r : ℕ) (hr : ¬ t4BookRough r n a=true) :
      |t4BookTotal G.1 r/(n:ℝ)^2-t4FreeB^(2*r)|≤1/2000 := by
    rw [t4_carrier_book_total r a]
    exact (lt_of_not_ge (fun hR=>hr (decide_eq_true hR))).le
  have h1 := hh 1 h.1
  have h2 := hh 2 h.2.1
  have h3 := hh 3 h.2.2
  rw [←hC,show (2*1:ℕ)=2 by decide,t4_freeB_square] at h1
  rw [←hC,pow_mul,t4_freeB_square,show (1/2:ℝ)^2=1/4 by norm_num] at h2
  rw [←hC,pow_mul,t4_freeB_square,show (1/2:ℝ)^3=1/8 by norm_num] at h3
  have hV' : 20000≤Fintype.card (V⊕Bool) := by rw [hC]; dsimp [n]; omega
  have hA := t4_free_gate_on_three_books G.1 G.2.2.1 hV' h1 h2 h3
  have hN : (Fintype.card V:ℝ)≤Fintype.card (V⊕Bool) := by rw [hC]; dsimp [n]; push_cast; linarith
  have hG := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤(Fintype.card V:ℝ)) hN 2)
    (by norm_num : (0:ℝ)≤3003/10000)).trans hA
  have hB' : ((freeFullSites G.1).card:ℝ)<(3003/10000:ℝ)*(Fintype.card V:ℝ)^2 :=
    of_decide_eq_true hB
  exact (not_lt_of_ge hG) hB'
theorem actual_static_free_gate {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop) :
    Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i)) (t4ActualFreeBad (V:=W i)))
      atTop (𝓝 0) := by
  classical
  let n (i : ℕ) := Fintype.card (W i)+2
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop.mpr (fun b=>(tendsto_atTop.mp hInf b).mono (fun _ h=>by dsimp [n]; omega))
  let M (r i : ℕ) := weightedTest (fullWeight (t4RankN (n i))) (t4BookRough r (n i))
  have hM (r : ℕ) (hr : 1≤r) (hr3 : r≤3) : Tendsto (M r) atTop (𝓝 0) :=
    (t4_book_rough_mass_zero r hr hr3).comp hn
  have hUp : Tendsto (fun i=>M 1 i+M 2 i+M 3 i) atTop (𝓝 0) := by
    simpa only [add_zero] using ((hM 1 (by decide) (by decide)).add
      (hM 2 (by decide) (by decide))).add (hM 3 (by decide) (by decide))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
  · exact Eventually.of_forall fun i=>by
      unfold weightedTest
      exact sum_nonneg (fun G _=>by split; exact actualPhysicalStaticMass_nonneg _ G; exact le_rfl)
  · filter_upwards [hInf.eventually_ge_atTop (20000:ℕ)] with i hi
    unfold actualPhysicalStaticMass actualStaticRankPush
    rw [weightedTest_pushforward_finite]
    unfold M weightedTest
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro a _
    let w := fullWeight (t4RankN (n i)) a
    have hw : 0≤w := fullWeight_nonneg _ _
    have hCase := t4_carrier_free_bad_requires_book_rough hi a
    change (if t4ActualFreeBad (physicalStaticRankCarrier (W i) a) then w else 0) ≤
      (if t4BookRough 1 (n i) a then w else 0)+(if t4BookRough 2 (n i) a then w else 0)+
        (if t4BookRough 3 (n i) a then w else 0)
    by_cases h : t4ActualFreeBad (physicalStaticRankCarrier (W i) a)=true
    · rw [ite_eq_left h]
      rcases hCase h with h1|h2|h3
      · rw [ite_eq_left h1]
        split <;> split <;> linarith
      · rw [ite_eq_left h2]
        split <;> split <;> linarith
      · rw [ite_eq_left h3]
        split <;> split <;> linarith
    · rw [ite_eq_right h]
      split <;> split <;> split <;> linarith
end
end JSP960.BookPrivateCavity.SameM

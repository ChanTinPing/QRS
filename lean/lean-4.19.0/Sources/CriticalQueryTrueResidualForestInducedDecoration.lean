module

public import CriticalQueryTrueResidualForestCleanDecoration
public import CriticalQueryTrueResidualForestLabelings
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Attach one vertex at a time. The next parent can depend on all labels
already exposed; only the physical row cap matters in the collision bill. -/
def forestForbiddenDecorationMass (A : V→V→ℝ) (par : List V→V)
    (bad : List V→V→Prop) [DecidableRel bad] : ℕ→List V→ℝ
  | 0, _ => 1
  | k+1, seen => ∑ x : V,if bad seen x then 0 else
      A (par seen) x*forestForbiddenDecorationMass A par bad k (seen++[x])

omit [DecidableEq V] in
theorem forest_forbidden_decoration_mass_corridor
    (P : V→V→ℝ) (par : List V→V) (bad : List V→V→Prop) [DecidableRel bad]
    (b : ℝ) (hb : 0≤b)
    (hP : ∀ x y,0≤P x y) (hRow : ∀ x,∑ y,P x y=1)
    (hBad : ∀ seen,∑ x : V,(if bad seen x then P (par seen) x else 0)≤(seen.length:ℝ)*b)
    (k : ℕ) (seen : List V) :
    0≤forestForbiddenDecorationMass P par bad k seen ∧
    forestForbiddenDecorationMass P par bad k seen≤1 ∧
    1-b*(k:ℝ)*((seen.length:ℝ)+k)≤forestForbiddenDecorationMass P par bad k seen := by
  induction k generalizing seen with
  | zero => simp [forestForbiddenDecorationMass]
  | succ k ih =>
      let W := fun x=>forestForbiddenDecorationMass P par bad k (seen++[x])
      let p := P (par seen)
      have hp (x : V) : 0≤p x := hP _ _
      constructor
      · unfold forestForbiddenDecorationMass
        exact sum_nonneg (fun x _=>by
          by_cases hx : bad seen x
          · rw [ite_eq_left hx]
          · rw [ite_eq_right hx]; exact mul_nonneg (hp x) (ih _).1)
      constructor
      · rw [forestForbiddenDecorationMass,←hRow (par seen)]
        exact sum_le_sum (fun x _=>by
          by_cases hx : bad seen x
          · rw [ite_eq_left hx]; exact hp x
          · rw [ite_eq_right hx]; simpa only [mul_one] using
              (mul_le_mul_of_nonneg_left (ih (seen++[x])).2.1 (hp x)))
      · let c := b*(k:ℝ)*((seen.length:ℝ)+1+k)
        have hc : 0≤c := by unfold c; positivity
        have hR : 1-forestForbiddenDecorationMass P par bad (k+1) seen=
            ∑ x : V,if bad seen x then p x else p x*(1-W x) := by
          rw [forestForbiddenDecorationMass,←hRow (par seen),←sum_sub_distrib]
          exact sum_congr rfl (fun x _=>by
            by_cases hx : bad seen x
            · rw [ite_eq_left hx,ite_eq_left hx,sub_zero]
            · rw [ite_eq_right hx,ite_eq_right hx,hRow]; unfold p W; ring)
        have hOne (x : V) : 1-W x≤c := by
          have h := (ih (seen++[x])).2.2
          simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] at h
          unfold W c
          linarith only [h]
        have hE : 1-forestForbiddenDecorationMass P par bad (k+1) seen≤(seen.length:ℝ)*b+c := by
          rw [hR]
          calc
            _ ≤ ∑ x : V,((if bad seen x then p x else 0)+p x*c) := by
              apply sum_le_sum
              intro x _
              by_cases hx : bad seen x
              · rw [ite_eq_left hx,ite_eq_left hx]
                exact le_add_of_nonneg_right (mul_nonneg (hp _) hc)
              · rw [ite_eq_right hx,ite_eq_right hx,zero_add]
                exact mul_le_mul_of_nonneg_left (hOne x) (hp x)
            _ ≤ _ := by
              rw [sum_add_distrib,←sum_mul,show (∑ x,p x)=1 from hRow _,one_mul]
              apply add_le_add_left
              exact hBad seen
        have hBudget : (seen.length:ℝ)*b+c≤b*((k+1:ℕ):ℝ)*((seen.length:ℝ)+((k+1:ℕ):ℝ)) := by
          unfold c
          push_cast
          nlinarith only [mul_nonneg hb (show 0≤(k:ℝ)+1 by positivity)]
        linarith only [hE.trans hBudget]


def forestDecoratedChordBad (G : SimpleGraph V) (par : List V→V)
    (seen : List V) (z : V) : Prop :=
  z∈seen ∨ ∃ y∈seen,y≠par seen ∧ G.Adj y z

theorem forest_decorated_chord_row_cost (G : SimpleGraph V) (P : V→V→ℝ)
    (par : List V→V) (b c : ℝ) (hb : 0≤b) (hc : 0≤c)
    (hP : ∀ x y,0≤P x y) (hCap : ∀ x y,P x y≤b)
    (hCD : ∀ x y,x≠y → (∑ z,if G.Adj y z then P x z else 0)≤c)
    (seen : List V) :
    (∑ z : V,if forestDecoratedChordBad G par seen z then P (par seen) z else 0)≤
      (seen.length:ℝ)*(b+c) := by
  classical
  let p := P (par seen)
  let U := seen.toFinset.erase (par seen)
  have hp (x : V) : 0≤p x := hP _ _
  have hPt (z : V) :
      (if forestDecoratedChordBad G par seen z then p z else 0) ≤
        (if z∈seen then p z else 0)+(∑ y∈U,if G.Adj y z then p z else 0) := by
    have hNon : 0≤∑ y∈U,if G.Adj y z then p z else 0 :=
      sum_nonneg (fun y _=>by by_cases h : G.Adj y z <;> simp [h,hp z])
    by_cases hz : z∈seen
    · have hB : forestDecoratedChordBad G par seen z := Or.inl hz
      rw [ite_eq_left hB,ite_eq_left hz]
      exact le_add_of_nonneg_right hNon
    by_cases hB : forestDecoratedChordBad G par seen z
    · rw [ite_eq_left hB,ite_eq_right hz,zero_add]
      rcases hB with ht|⟨y,hy,hy',hyz⟩
      · exact (hz ht).elim
      · have hyU : y∈U := mem_erase.mpr ⟨hy',by simpa using hy⟩
        have h := single_le_sum (s:=U) (f:=fun y=>if G.Adj y z then p z else 0)
          (fun y _=>by by_cases h : G.Adj y z <;> simp [h,hp z]) hyU
        rwa [ite_eq_left hyz] at h
    · rw [ite_eq_right hB,ite_eq_right hz,zero_add]
      exact hNon
  have hLen : (seen.toFinset.card:ℝ)≤seen.length := by exact_mod_cast List.toFinset_card_le seen
  calc
    _ ≤ ∑ z : V,((if z∈seen then p z else 0)+(∑ y∈U,if G.Adj y z then p z else 0)) :=
      sum_le_sum (fun z _=>hPt z)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_comm (s:=(univ:Finset V)) (t:=U),mul_add]
      apply add_le_add
      · rw [←sum_filter]
        have he : (univ.filter (·∈seen))=seen.toFinset := by ext z; simp
        rw [he]
        exact ((sum_le_sum (s:=seen.toFinset) (fun z _=>hCap _ z)).trans_eq
          (by rw [sum_const,nsmul_eq_mul])).trans (mul_le_mul_of_nonneg_right hLen hb)
      · have hU : (U.card:ℝ)≤seen.length :=
          (by exact_mod_cast card_le_card (erase_subset (par seen) seen.toFinset) :
            (U.card:ℝ)≤seen.toFinset.card).trans hLen
        exact ((sum_le_sum (s:=U) (fun y hy=>hCD (par seen) y (mem_erase.mp hy).1.symm)).trans_eq
          (by rw [sum_const,nsmul_eq_mul])).trans (mul_le_mul_of_nonneg_right hU hc)

theorem forest_induced_decoration_probability (G : SimpleGraph V) (P : V→V→ℝ)
    (par : List V→V) (b c : ℝ) (hb : 0≤b) (hc : 0≤c)
    (hP : ∀ x y,0≤P x y) (hCap : ∀ x y,P x y≤b) (hRow : ∀ x,∑ y,P x y=1)
    (hCD : ∀ x y,x≠y → (∑ z,if G.Adj y z then P x z else 0)≤c)
    (k : ℕ) (seen : List V) :
    0≤forestForbiddenDecorationMass P par (forestDecoratedChordBad G par) k seen ∧
    forestForbiddenDecorationMass P par (forestDecoratedChordBad G par) k seen≤1 ∧
    1-(b+c)*(k:ℝ)*((seen.length:ℝ)+k)≤
      forestForbiddenDecorationMass P par (forestDecoratedChordBad G par) k seen :=
  forest_forbidden_decoration_mass_corridor P par (forestDecoratedChordBad G par)
    (b+c) (add_nonneg hb hc) hP hRow
    (forest_decorated_chord_row_cost G P par b c hb hc hP hCap hCD) k seen

omit [DecidableEq V] in
theorem forest_forbidden_decoration_degree_sandwich (A P : V→V→ℝ) (d : V→ℝ)
    (par : List V→V) (bad : List V→V→Prop) [DecidableRel bad] (lo hi : ℝ) (hlo : 0≤lo) (hhi : 0≤hi)
    (hd : ∀ x,lo≤d x ∧ d x≤hi) (hP : ∀ x y,0≤P x y)
    (hA : ∀ x y,A x y=d x*P x y) (k : ℕ) (seen : List V) :
    0≤forestForbiddenDecorationMass P par bad k seen ∧
    lo^k*forestForbiddenDecorationMass P par bad k seen≤forestForbiddenDecorationMass A par bad k seen ∧
    forestForbiddenDecorationMass A par bad k seen≤hi^k*forestForbiddenDecorationMass P par bad k seen := by
  induction k generalizing seen with
  | zero => simp [forestForbiddenDecorationMass]
  | succ k ih =>
    simp only [forestForbiddenDecorationMass]
    refine ⟨sum_nonneg (fun x _=>by
      by_cases hx : bad seen x
      · rw [ite_eq_left hx]
      · rw [ite_eq_right hx]; exact mul_nonneg (hP _ _) (ih _).1),?_⟩
    constructor
    · rw [mul_sum]
      apply sum_le_sum
      intro x _
      by_cases hx : bad seen x
      · rw [ite_eq_left hx,ite_eq_left hx,mul_zero]
      · rw [ite_eq_right hx,ite_eq_right hx,hA,pow_succ']
        have hP0 := hP (par seen) x
        have hA0 := mul_nonneg (hlo.trans (hd (par seen)).1) hP0
        have hT0 := mul_nonneg (pow_nonneg hlo k) (ih (seen++[x])).1
        calc
          _ = (lo*P (par seen) x)*(lo^k*forestForbiddenDecorationMass P par bad k (seen++[x])) := by ring
          _ ≤ (d (par seen)*P (par seen) x)*(lo^k*forestForbiddenDecorationMass P par bad k (seen++[x])) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hd _).1 hP0) hT0
          _ ≤ _ := mul_le_mul_of_nonneg_left (ih (seen++[x])).2.1 hA0
    · rw [mul_sum]
      apply sum_le_sum
      intro x _
      by_cases hx : bad seen x
      · rw [ite_eq_left hx,ite_eq_left hx,mul_zero]
      · rw [ite_eq_right hx,ite_eq_right hx,hA,pow_succ']
        have hP0 := hP (par seen) x
        have hA0 := mul_nonneg (hlo.trans (hd (par seen)).1) hP0
        have hT0 := mul_nonneg (pow_nonneg hhi k) (ih (seen++[x])).1
        calc
          _ ≤ (d (par seen)*P (par seen) x)*(hi^k*forestForbiddenDecorationMass P par bad k (seen++[x])) :=
            mul_le_mul_of_nonneg_left (ih (seen++[x])).2.2 hA0
          _ ≤ (hi*P (par seen) x)*(hi^k*forestForbiddenDecorationMass P par bad k (seen++[x])) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hd _).2 hP0) hT0
          _ = _ := by ring

theorem forest_induced_decoration_physical_count
    (G : SimpleGraph V) (A P : V→V→ℝ) (d : V→ℝ) (par : List V→V)
    (lo hi b c : ℝ) (hlo : 0≤lo) (hhi : 0≤hi) (hb : 0≤b) (hc : 0≤c)
    (hP : ∀ x y,0≤P x y) (hCap : ∀ x y,P x y≤b) (hRow : ∀ x,∑ y,P x y=1)
    (hCD : ∀ x y,x≠y → (∑ z,if G.Adj y z then P x z else 0)≤c)
    (hd : ∀ x,lo≤d x ∧ d x≤hi) (hA : ∀ x y,A x y=d x*P x y)
    (k : ℕ) (seen : List V) :
    let C := forestForbiddenDecorationMass A par (forestDecoratedChordBad G par) k seen
    lo^k*(1-(b+c)*(k:ℝ)*((seen.length:ℝ)+k))≤C ∧ C≤hi^k := by
  dsimp only
  have h := forest_induced_decoration_probability G P par b c hb hc hP hCap hRow hCD k seen
  have hD := forest_forbidden_decoration_degree_sandwich A P d par
    (forestDecoratedChordBad G par) lo hi hlo hhi hd hP hA k seen
  exact ⟨(mul_le_mul_of_nonneg_left h.2.2 (pow_nonneg hlo _)).trans hD.2.1,
    hD.2.2.trans (by simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left h.2.1 (pow_nonneg hhi k)))⟩

end
end JSP960.CriticalQuery.FixedSample


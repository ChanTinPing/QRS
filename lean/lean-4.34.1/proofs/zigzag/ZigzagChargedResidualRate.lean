module

public import ZigzagLargePlacementTail
public import ZigzagSmallChargedActivity
public import ZigzagResidualActivity
@[expose] public section

/-! The residual activity after splitting the denominator and adding
a per-vertex charge. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X : Type} [DecidableEq X]

theorem scaledPlacementTerm_two_le_direct {x b : ℕ} (hx : 0 < x) (hb : 0 < b)
    (room : (x:ℝ)/2 ≤ ((x-b:ℕ):ℝ)) : scaledPlacementTerm x b 2 ≤ 8*(b:ℝ)^2 := by
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have xp : 0 < (x:ℝ) := by exact_mod_cast hx
  have dp : 0 < ((x-b:ℕ):ℝ) := by linarith
  have c : ((b-1:ℕ):ℝ) ≤ b := Nat.cast_le.mpr (Nat.sub_le b 1)
  have d : (b.choose 2:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow b 2
  have inv : 1/((x-b:ℕ):ℝ) ≤ 2/(x:ℝ) := by
    apply (div_le_div_iff₀ dp xp).mpr
    linarith
  unfold scaledPlacementTerm placementTerm
  norm_num only [Nat.reduceSub,Nat.descFactorial_one,show (2:ℕ).choose 2 = 1 from rfl,pow_one]
  calc
    _ ≤ (x/b)*((b:ℝ)^2*x*b*2*(2/x)^2) := by gcongr
    _ = _ := by field_simp [bp.ne',xp.ne']; ring

set_option maxHeartbeats 900000 in
theorem residualChargedActivity_le (V : Finset X) (rows cols : Finset (Finset X))
    {b N L : ℕ} (hb : 3 ≤ b) (hv : b < V.card)
    (room : (V.card:ℝ)/2 ≤ ((V.card-b:ℕ):ℝ))
    (rSub : ∀ D ∈ rows, D ⊆ V) (cSub : ∀ D ∈ cols, D ⊆ V)
    (rCap : ∀ D ∈ rows, D.card ≤ b) (cCap : ∀ D ∈ cols, D.card ≤ b)
    (rDis : (rows : Set (Finset X)).PairwiseDisjoint id)
    (cDis : (cols : Set (Finset X)).PairwiseDisjoint id)
    {a : ℝ} (aSmall : (V.card:ℝ)/N*exp (a+2) ≤ exp 4)
    (aLarge : (V.card:ℝ)/N*exp (a+(L:ℝ)/N) ≤ exp (2/(b:ℝ))) :
    residualChargedActivity V rows cols b N L a (fun c => 4*b < 5*(cellVertices c).card) ≤
      8*exp 8*(b:ℝ)^2 +
      (∑ j ∈ (Ico 3 b).filter (fun j => 5*j ≤ 4*b), (exp 4)^j*scaledPlacementTerm V.card b j) +
      exp 2*(∑ j ∈ Ico 3 b, scaledPlacementTerm V.card b j) := by
  let x := V.card
  let row (i : rows) := i.val
  let column (i : cols) := i.val
  let C := cellCatalogue (J:=cols) V row
  let sz (c : CellWitness rows cols X) := (cellVertices c).card
  let A (j : ℕ) := if 5*j ≤ 4*b then (exp 4)^j else exp 2
  let w (j : ℕ) := A j*(2:ℝ)^(j.choose 2)
  let F (c : CellWitness rows cols X) := cellActivity V column (fun c => w (sz c)) c
  have xp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by unfold x; omega)
  have An (j) : 0 ≤ A j := by unfold A; split <;> positivity
  have point (c : CellWitness rows cols X) (hc : c ∈ residualCatalogue V rows cols b) :
      occupancyChargedWeight overlapWeight a c*cellSlotNumerator column c*
        fixedCellPayment N L (fun c => 4*b < 5*(cellVertices c).card) c ≤ F c := by
    let j := sz c
    let R := if 4*b < 5*j then (L:ℝ)/N else 2
    have csize : j < b := (mem_filter.mp hc).2
    have factor : ((N:ℝ)⁻¹*exp (a+R))^j ≤ A j*((x:ℝ)⁻¹)^j := by
      have base (r s : ℝ) (h : (x:ℝ)/N*exp (a+r) ≤ exp s) :
          ((N:ℝ)⁻¹*exp (a+r))^j ≤ (exp s)^j*((x:ℝ)⁻¹)^j := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        rw [← div_eq_mul_inv]
        apply (le_div_iff₀ xp).mpr
        convert h using 1
        ring
      by_cases h : 5*j ≤ 4*b
      · unfold R A
        rw [ite_eq_left h,ite_eq_right (not_lt.mpr h)]
        exact base 2 4 aSmall
      · unfold R A
        rw [ite_eq_right h,ite_eq_left (lt_of_not_ge h)]
        refine (base ((L:ℝ)/N) (2/(b:ℝ)) aLarge).trans ?_
        rw [← exp_natCast_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply exp_le_exp.mpr
        have bp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
        have le : (j:ℝ) ≤ b := Nat.cast_le.mpr csize.le
        rw [← mul_div_assoc]
        exact (div_le_iff₀ bp).mpr (by linarith)
    have edge : 0 ≤ cellSlotNumerator column c := by unfold cellSlotNumerator; positivity
    have le : occupancyChargedWeight overlapWeight a c ≤ exp (a*j)*(2:ℝ)^(j.choose 2) := by
      unfold occupancyChargedWeight overlapWeight j sz
      rw [add_comm (1:ℝ),sub_add_cancel]
      exact sub_le_self _ zero_le_one
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le edge) (by unfold fixedCellPayment; positivity)).trans ?_
    have e :
        exp (a*j)*(2:ℝ)^(j.choose 2)*cellSlotNumerator column c*
          fixedCellPayment N L (fun c => 4*b < 5*(cellVertices c).card) c =
        (2:ℝ)^(j.choose 2)*cellSlotNumerator column c*(((N:ℝ)⁻¹*exp (a+R))^j) := by
      have Fp : fixedCellPayment N L (fun c => 4*b < 5*(cellVertices c).card) c =
          (((N:ℝ)⁻¹)*exp R)^j := by
        by_cases hc : 4*b < 5*(cellVertices c).card
        · simp only [fixedCellPayment,R,j,sz,ite_eq_left hc]
        · simp only [fixedCellPayment,R,j,sz,ite_eq_right hc]
      rw [Fp]
      simp only [exp_add,mul_pow,← exp_natCast_mul,show a*(j:ℝ) = (j:ℝ)*a by ring]
      ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left factor (by positivity)).trans_eq ?_
    unfold F cellActivity w
    change _ = A j*(2:ℝ)^(j.choose 2)*cellSlotNumerator column c*((x:ℝ)⁻¹)^j
    ring
  refine (sum_le_sum point).trans ?_
  have sumSize := sum_fiberwise_of_maps_to (s:=residualCatalogue V rows cols b) (t:=Ico 2 b)
    (g:=sz) (fun c hc => mem_Ico.mpr ⟨((cellCatalogue_mem V row c).mp (mem_filter.mp hc).1).2,
      (mem_filter.mp hc).2⟩) F
  have eq (j) (hj : j ∈ Ico 2 b) :
      (residualCatalogue V rows cols b).filter (fun c => sz c = j) = C.filter (fun c => sz c = j) := by
    ext c
    simp only [residualCatalogue,mem_filter,C,row]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by change sz c < b; rw [h.2]; exact (mem_Ico.mp hj).2⟩,h.2⟩⟩
  rw [← sumSize,sum_congr rfl (fun j hj => congrArg (fun S => ∑ c ∈ S, F c) (eq j hj))]
  have Rcap (i : rows) : (row i ∩ V).card ≤ b := (card_le_card inter_subset_left).trans (rCap _ i.property)
  have Rtot : ∑ i : rows, (row i ∩ V).card ≤ V.card := by
    have e (i : rows) : row i ∩ V = row i := inter_eq_left.mpr (rSub _ i.property)
    simpa only [e,row] using placement_capacities_total V rows rSub rDis
  have Ctot : ∑ j : cols, (column j).card ≤ V.card := placement_capacities_total V cols cSub cDis
  refine (sum_le_sum (g:=fun j => A j*scaledPlacementTerm V.card b j) (fun j hj => ?_)).trans ?_
  · have E := cellActivity_le_placementTerm V row column (by omega : 0 < b) hv (mem_Ico.mp hj).1
      Rcap (fun j => cCap _ j.property) Rtot Ctot w (An j) (by unfold w; exact le_rfl)
    have z : F = cellActivity V column (fun c => w (cellVertices c).card) := rfl
    rw [z]
    simpa only [C,sz,scaledPlacementTerm,mul_assoc] using E
  have si : Ico 2 b = insert 2 (Ico 3 b) := by ext j; simp only [mem_Ico,mem_insert]; omega
  rw [si,sum_insert (by simp)]
  have a₂ : A 2 = exp 8 := by unfold A; rw [ite_eq_left (by omega),← exp_natCast_mul]; norm_num
  rw [add_assoc]
  refine add_le_add ?_ ?_
  · rw [a₂]
    refine (mul_le_mul_of_nonneg_left (scaledPlacementTerm_two_le_direct (by omega) (by omega) room) (exp_pos _).le).trans_eq ?_
    ring
  · rw [← sum_filter_add_sum_filter_not (Ico 3 b) (fun j => 5*j ≤ 4*b)]
    refine add_le_add ?_ ?_
    · exact (sum_congr rfl (fun j hj => by unfold A; rw [ite_eq_left (mem_filter.mp hj).2])).le
    · trans ∑ j ∈ (Ico 3 b).filter (fun j => ¬ 5*j ≤ 4*b), exp 2*scaledPlacementTerm V.card b j
      · exact (sum_congr rfl (fun j hj => by unfold A; rw [ite_eq_right (mem_filter.mp hj).2])).le
      · rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun j _ _ => scaledPlacementTerm_nonneg _ _ j)) (exp_pos _).le

end Response.Zigzag.Replica.FibreRepair

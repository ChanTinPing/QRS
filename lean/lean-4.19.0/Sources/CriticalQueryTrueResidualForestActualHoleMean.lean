module

public import CriticalQueryTrueResidualForestActualHolePair
public import CriticalQueryTrueResidualForestDensityWeighted
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

lemma forest_exp_negative_lipschitz (a b : ℝ) (ha : a≤0) (hb : b≤0) :
    |Real.exp a-Real.exp b|≤|a-b| := by
  wlog h : b≤a generalizing a b
  · rw [abs_sub_comm (Real.exp a),abs_sub_comm a]
    exact this b a hb ha (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),abs_of_nonneg (sub_nonneg.mpr h)]
  have hSplit : Real.exp a-Real.exp b=Real.exp a*(1-Real.exp (b-a)) := by
    rw [mul_sub,mul_one,←Real.exp_add,show a+(b-a)=b by ring]
  rw [hSplit]
  have hExp : 1-Real.exp (b-a)≤a-b := by linarith only [Real.add_one_le_exp (b-a)]
  exact (mul_le_mul_of_nonneg_left hExp (Real.exp_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr ha) (sub_nonneg.mpr h)).trans_eq (one_mul _))

theorem forest_hole_pair_forbidden_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (x y : V) (B : ℕ)
    (hB : (R.filter (fun z=>G.Adj x z ∧ G.Adj y z)).card≤B) :
    let dx := (R.filter (G.Adj x)).card
    let dy := (R.filter (G.Adj y)).card
    let b := R.card-(forestHolePairRoster G R x y).card
    b≤dx+dy+2 ∧ dx+dy≤b+B := by
  let X := R.filter (G.Adj x)
  let Y := R.filter (G.Adj y)
  let Z := (insert x X∪insert y Y)∩R
  let U := forestHolePairRoster G R x y
  have hEq : U=R\Z := by
    ext z
    simp only [U,forestHolePairRoster,forestHoleExclusion,Z,X,Y,mem_inter,mem_union,mem_insert,mem_erase,
      mem_filter,mem_sdiff]
    tauto
  have hZ : Z⊆R := inter_subset_right
  have hb : R.card-U.card=Z.card := by
    rw [hEq,card_sdiff_of_subset hZ]
    exact Nat.sub_sub_self (card_le_card hZ)
  have hXY : X∩Y=R.filter (fun z=>G.Adj x z ∧ G.Adj y z) := by
    ext z
    simp only [mem_inter, X,Y,mem_filter]
    tauto
  have hSub : X∪Y⊆Z := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact mem_inter.mpr ⟨mem_union_left _ (mem_insert_of_mem h),(mem_filter.mp h).1⟩
    · exact mem_inter.mpr ⟨mem_union_right _ (mem_insert_of_mem h),(mem_filter.mp h).1⟩
  have hUcard : Z.card≤X.card+Y.card+2 := by
    have a := card_le_card (inter_subset_left : Z⊆insert x X∪insert y Y)
    change Z.card≤(insert x X∪insert y Y).card at a
    have b := card_union_le (insert x X) (insert y Y)
    have c := card_insert_le x X
    have d := card_insert_le y Y
    omega
  have hL : X.card+Y.card≤Z.card+B := by
    have a := card_le_card hSub
    have b : (X∩Y).card≤B := by simpa only [hXY] using hB
    have c := card_union_add_card_inter X Y
    omega
  change R.card-U.card≤X.card+Y.card+2 ∧ X.card+Y.card≤R.card-U.card+B
  rw [hb]
  exact ⟨hUcard,hL⟩

theorem forest_hole_pair_log_product_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (k B : ℕ) (x y : V) (hx : x∈R) (hy : y∈R) (hk : k<R.card)
    (hB : (R.filter (fun z=>G.Adj x z ∧ G.Adj y z)).card≤B)
    (hSmall : 2*(R.card-(forestHolePairRoster G R x y).card)≤R.card-k) :
    let N := (R.card:ℝ)
    let dx := ((R.filter (G.Adj x)).card:ℝ)
    let dy := ((R.filter (G.Adj y)).card:ℝ)
    let b := ((R.card-(forestHolePairRoster G R x y).card:ℕ):ℝ)
    let ρ := (k:ℝ)/N
    |forestHolePairMass G R k x y-Real.exp (-ρ*dx)*Real.exp (-ρ*dy)|≤
      (k:ℝ)*(2*(b/(N-k))^2+b*k/(N*(N-k)))+ρ*((B:ℝ)+2) := by
  dsimp only
  let U := forestHolePairRoster G R x y
  let b := R.card-U.card
  let ρ := (k:ℝ)/(R.card:ℝ)
  let dx := ((R.filter (G.Adj x)).card:ℝ)
  let dy := ((R.filter (G.Adj y)).card:ℝ)
  have hU : U⊆R :=
    (inter_subset_left : U⊆forestHoleExclusion G R x).trans
      ((sdiff_subset : R.erase x \ R.filter (G.Adj x)⊆R.erase x).trans (erase_subset _ _))
  have hUcard : R.card-b=U.card := Nat.sub_sub_self (card_le_card hU)
  have hkU : k≤U.card := by
    change 2*b≤R.card-k at hSmall
    omega
  have hLog := forest_hypergeom_avoid_log R.card b k hk hSmall
  rw [hUcard] at hLog
  change |Real.log (forestHolePairMass G R k x y)+(k:ℝ)*(b:ℝ)/(R.card:ℝ)|≤_ at hLog
  have hρ : 0≤ρ := by dsimp [ρ]; positivity
  have hRate : |(b:ℝ)-dx-dy|≤(B:ℝ)+2 := by
    obtain ⟨hUp,hDown⟩ := forest_hole_pair_forbidden_count G R x y B hB
    have h1 : (b:ℝ)≤dx+dy+2 := by dsimp [b,dx,dy,U]; exact_mod_cast hUp
    have h2 : dx+dy≤(b:ℝ)+(B:ℝ) := by dsimp [b,dx,dy,U]; exact_mod_cast hDown
    exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1,show (0:ℝ)≤(B:ℝ) by positivity]⟩
  have hP : 0<forestHolePairMass G R k x y := by
    unfold forestHolePairMass
    exact div_pos (by exact_mod_cast Nat.choose_pos hkU) (by exact_mod_cast Nat.choose_pos hk.le)
  have hP1 := (forest_hole_pair_mass_unit_interval G R k x y hx hy hk.le).2
  have hCentered : Real.log (forestHolePairMass G R k x y)≤0 := Real.log_nonpos hP.le hP1
  have hS : -ρ*dx+-ρ*dy≤0 := by
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ) (Nat.cast_nonneg _))
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ) (Nat.cast_nonneg _))
  rw [←Real.exp_add,←Real.exp_log hP]
  refine (forest_exp_negative_lipschitz _ _ hCentered hS).trans ?_
  rw [show Real.log (forestHolePairMass G R k x y)-(-ρ*dx+-ρ*dy)=
    (Real.log (forestHolePairMass G R k x y)+ρ*(b:ℝ))+(-ρ)*((b:ℝ)-dx-dy) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_neg,abs_of_nonneg hρ]
  exact add_le_add (by simpa only [ρ,mul_div_assoc,div_mul_eq_mul_div,←mul_div_assoc] using hLog)
    (mul_le_mul_of_nonneg_left hRate hρ)

omit [DecidableEq V] in
theorem forest_adj_degree_card (R : Finset V) (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (∑ y∈R,forestAdjMatrix G x y)=((R.filter (G.Adj x)).card:ℝ) := by
  classical
  calc
    _ = ∑ y∈R,if G.Adj x y then (1:ℝ) else 0 := by
      exact sum_congr rfl (fun y _=>by by_cases h : G.Adj x y <;> simp [forestAdjMatrix,h])
    _ = _ := by rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]

/-- Finite quenched expectation of the actual signed hole density in
terms of host degree variance and maximum codegree. In particular,
replacing the bulk density by the whole host density does not create
a first-order drift from the varying occupancy weights. -/
theorem forest_actual_hole_signed_mean_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (k D B : ℕ) (hk : k<R.card)
    (hDeg : ∀ x∈R,(R.filter (G.Adj x)).card≤D)
    (hB : ∀ x∈R,∀ y∈R,x≠y → (R.filter (fun z=>G.Adj x z ∧ G.Adj y z)).card≤B)
    (hSmall : 2*(2*D+2)≤R.card-k)
    (p d : ℝ) (hp : 0≤p) (hd : d=p*(R.card:ℝ))
    (hMass : ∑ x∈R,∑ y∈R,forestAdjMatrix G x y=(R.card:ℝ)*d) :
    let N := (R.card:ℝ)
    let ρ := (k:ℝ)/N
    let b := ((2*D+2:ℕ):ℝ)
    let ε := (k:ℝ)*(2*(b/(N-k))^2+b*k/(N*(N-k)))+ρ*((B:ℝ)+2)
    |sliceMean R k (fun S=>forestAdjacencyDiscrepancy (residualClosedHole G R S) (forestAdjMatrix G) p)|≤
      p*N+ε*(2*N*d) + (2*ρ+((D:ℝ)+d)*ρ^2)*
        (∑ x∈R,((∑ y∈R,forestAdjMatrix G x y)-d)^2) := by
  dsimp only
  let N := (R.card:ℝ)
  let ρ := (k:ℝ)/N
  let b := ((2*D+2:ℕ):ℝ)
  let ε := (k:ℝ)*(2*(b/(N-k))^2+b*k/(N*(N-k)))+ρ*((B:ℝ)+2)
  let f := fun x=>Real.exp (-ρ*((R.filter (G.Adj x)).card:ℝ))
  let c := Real.exp (-ρ*d)
  let S := ∑ x∈R,((∑ y∈R,forestAdjMatrix G x y)-d)^2
  have hN : 0<N := by unfold N; exact_mod_cast (by omega : 0<R.card)
  have hNk : 0<N-k := sub_pos.mpr (by unfold N; exact_mod_cast hk)
  have hρ : 0≤ρ := div_nonneg (Nat.cast_nonneg _) hN.le
  have hε : 0≤ε := by unfold ε; positivity
  have hD : ∀ x∈R,(∑ y∈R,forestAdjMatrix G x y)≤(D:ℝ) := by
    intro x hx
    rw [forest_adj_degree_card]
    exact_mod_cast hDeg x hx
  have hF (x : V) (_ : x∈R) : 0≤f x ∧ f x≤1 := ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ) (Nat.cast_nonneg _))⟩
  have hPair (x : V) (hx : x∈R) (y : V) (hy : y∈R) (hxy : x≠y) :
      |forestHolePairMass G R k x y-f x*f y|≤ε := by
    let b' := R.card-(forestHolePairRoster G R x y).card
    have hCount := (forest_hole_pair_forbidden_count G R x y B (hB x hx y hy hxy)).1
    have hbn : b'≤2*D+2 := by
      change b'≤(R.filter (G.Adj x)).card+(R.filter (G.Adj y)).card+2 at hCount
      have hxD := hDeg x hx
      have hyD := hDeg y hy
      omega
    have hbr : (b':ℝ)≤b := by dsimp [b]; exact_mod_cast hbn
    have hSmall' : 2*b'≤R.card-k := by omega
    have hBase := forest_hole_pair_log_product_bound G R k B x y hx hy hk (hB x hx y hy hxy) hSmall'
    refine hBase.trans ?_
    change (k:ℝ)*(2*((b':ℝ)/(N-k))^2+(b':ℝ)*k/(N*(N-k)))+ρ*((B:ℝ)+2)≤ε
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hNk.le)
          (div_le_div_of_nonneg_right hbr hNk.le) 2) (by norm_num)
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbr (Nat.cast_nonneg _)) (mul_nonneg hN.le hNk.le)
  have hMean := forest_hole_signed_mean_product_approx G R k hk.le p ε hp hε f hF hPair
  have hdn : 0≤d := hd.symm ▸ mul_nonneg hp hN.le
  have hA (x : V) (_ : x∈R) (y : V) (_ : y∈R) : 0≤forestAdjMatrix G x y := by
    unfold forestAdjMatrix
    split <;> norm_num
  have hProduct := forest_centered_weighted_density_l2 R (forestAdjMatrix G) p d (D:ℝ) c ρ hp
    (Real.exp_nonneg _) hA (forest_adj_matrix_symm G) hd hD hMass f (by
      intro x hx
      rw [forest_adj_degree_card]
      have hh := forest_exp_negative_lipschitz (-ρ*((R.filter (G.Adj x)).card:ℝ)) (-ρ*d)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ) (Nat.cast_nonneg _))
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ) hdn)
      rw [←mul_sub,abs_mul,abs_neg,abs_of_nonneg hρ] at hh
      exact hh)
  have hC : c≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ) hdn)
  have hS : 0≤S := sum_nonneg (fun _ _=>sq_nonneg _)
  let F := ∑ x∈R,∑ y∈R,(forestAdjMatrix G x y-p)*f x*f y
  let M := sliceMean R k (fun T=>forestAdjacencyDiscrepancy (residualClosedHole G R T) (forestAdjMatrix G) p)
  change |M|≤_
  rw [show M=(M-F)+F by ring]
  refine (abs_add_le _ _).trans ?_
  have hE' : p*N+ε*((∑ x∈R,∑ y∈R,forestAdjMatrix G x y)+p*N^2)=p*N+ε*(2*N*d) := by
    dsimp [N]
    rw [hMass,hd]
    ring
  have hProduct' : |F|≤(2*ρ+((D:ℝ)+d)*ρ^2)*S :=
    hProduct.trans (mul_le_mul_of_nonneg_right (add_le_add_left
      (by linarith only [mul_le_mul_of_nonneg_right hC hρ]) _) hS)
  exact add_le_add (hMean.trans_eq hE') hProduct'

end
end JSP960.CriticalQuery.FixedSample


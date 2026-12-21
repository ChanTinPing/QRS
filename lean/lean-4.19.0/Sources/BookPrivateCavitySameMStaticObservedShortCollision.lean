module

public import BookPrivateCavitySameMStaticObservedCycleTransport
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def staticCommonGatedMoment {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (kept : StaticParityGraphType V k→Bool) (f : StaticParityGraphType V k→ℝ) : ℝ :=
  ∑ G, if kept G then staticCommonMass P G*f G else 0

theorem staticCommonGatedMoment_mono {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (kept : StaticParityGraphType V k→Bool)
    (f g : StaticParityGraphType V k→ℝ) (h : ∀ G,kept G=true → f G≤g G) :
    staticCommonGatedMoment P kept f≤staticCommonGatedMoment P kept g := by
  apply Finset.sum_le_sum
  intro G _
  cases hG : kept G
  · simp [hG]
  · simp only [hG,if_true]
    exact mul_le_mul_of_nonneg_left (h G hG) (le_min (hP G)
      (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _))

theorem staticCommonGatedMoment_sum {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (kept : StaticParityGraphType V k→Bool) {E : Type*} (J : Finset E)
    (f : E→StaticParityGraphType V k→ℝ) :
    staticCommonGatedMoment P kept (fun G=>∑ j∈J,f j G)=
      ∑ j∈J,staticCommonGatedMoment P kept (f j) := by
  unfold staticCommonGatedMoment
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro G _
  cases hG : kept G <;> simp [hG,Finset.mul_sum]

theorem staticCommonGatedMoment_mul {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (kept : StaticParityGraphType V k→Bool) (C : ℝ) (f : StaticParityGraphType V k→ℝ) :
    staticCommonGatedMoment P kept (fun G=>C*f G)=C*staticCommonGatedMoment P kept f := by
  unfold staticCommonGatedMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro G _
  cases hG : kept G <;> simp [hG,mul_left_comm]

noncomputable def fullXorCycleTotal {k : ℕ} (R : Finset ℕ) (G : StaticParityGraphType V k) : ℝ :=
  ∑ u : V⊕Bool,∑ v : V⊕Bool,∑ L∈R,((simpleCycleTailRoster (xorNeighborhood G.1 u v) L).card:ℝ)

theorem actualCommon_cycle_total_budget {k : ℕ} (hk : k<2) (d r : ℕ) (R : Finset ℕ)
    (hR : ∀ L∈R,2≤L) (B : ℝ) (hB : 0≤B)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (hHost : ∀ G u v,keptGraph G=true → u≠v → StaticActualHostRegime d r (rootPairRelabel G u v))
    (hShort : ∀ G,keptGraph G=true → ∀ L∈R,((simpleCycleTailRoster (fullNeighbors G.1) L).card:ℝ)≤B*(d:ℝ)^L)
    (hCrops : ∀ (A : V→V→Bool) (sym : ∀ x y,A x y=A y x) (b : Sym2 V→Bool)
      (Base : RowState V) (p : Finset V) (d : ℕ),StaticExteriorInput A sym b Base p d →
      ∀ X Y : RowState V,rowPairEligible d X Y → actualCropParityBounds A sym b Base X Y p)
    (hd : 0<d)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 10≤Fintype.card V)
    (hSharp : (Fintype.card V:ℝ)*Real.exp (-(Fintype.card V:ℝ)^(9/16:ℝ)/80)≤1/2)
    (hSmall : ∀ L∈R,(L:ℝ)*fixedMaskQ (Fintype.card V) +
      staticSharpMaskEnvelope (Fintype.card V)≤1/2) :
    staticCommonGatedMoment P keptGraph (fullXorCycleTotal R)≤
      ((Fintype.card (V⊕Bool):ℝ)^2*(R.card:ℝ))*(4*(200*Real.exp 4)*B) := by
  classical
  let n := (Fintype.card V:ℝ)
  let z := pinActivityCap n
  have hz : 0≤z := by unfold z pinActivityCap; positivity
  have hN' : 0<n := by change (0:ℝ)<(Fintype.card V:ℝ); exact_mod_cast (show 0<Fintype.card V by omega)
  have hdz : (d:ℝ)*z≤1 := ((physical_pin_branching_margin n d hN' hdHi).1).trans (by norm_num)
  unfold fullXorCycleTotal
  simp_rw [staticCommonGatedMoment_sum]
  refine le_trans (b:=∑ _u : V⊕Bool,∑ _v : V⊕Bool,∑ _L∈R,(4*(200*Real.exp 4)*B)) ?_ ?_
  · apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro v _
    apply Finset.sum_le_sum
    intro L hL
    have h := actualCommon_full_root_cycle_count hk d r L (hR L hL) (B*(d:ℝ)^L) (by positivity) u v
      P hP hMass keptGraph (fun G hG hne=>hHost G u v hG hne) (fun G hG=>hShort G hG L hL)
      hCrops hd hZ hdLo hdHi hN hSharp (hSmall L hL)
    refine h.trans ?_
    change 4*(200*Real.exp 4)*z^L*(B*(d:ℝ)^L)≤_
    calc
      _ = 4*(200*Real.exp 4)*B*((d:ℝ)*z)^L := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (mul_nonneg (Nat.cast_nonneg _) hz) hdz)
  · simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    ring_nf
    exact le_rfl


theorem globalTipWeight_near_codegree_bound (A : V→V→Bool) (u v : V) (m : ℝ) (r D : ℕ) (Z : ℝ)
    (hM : |m|≤Z) (hCodeg : ∀ x y,x≠y →
      (Finset.univ.filter (fun z=>A x z=true ∧ A y z=true)).card≤D)
    (z : V×V) (hz : z∈xorNearPairs A u v r) :
    |globalTipWeight A u v m z|≤(D:ℝ)+Z := by
  obtain ⟨⟨L,w⟩,hW,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hL,hw⟩ := Finset.mem_sigma.mp hW
  obtain ⟨⟨x,ha⟩,hD⟩ := (physicalXorPath_mem A u v L w).mp hw
  have hPos : 0<L := (Finset.mem_Icc.mp hL).1
  have hX := (allSimpleXorPath_xor_head hPos A u v w hw).1
  have heX : w.headD u=x := hostWalk_first _ _ _ _ ha _
  have hY := xorWalk_last_tip A u v L x w ha (heX ▸ hX) v
  have hNe : w.headD u≠w.getLastD v := by
    rw [heX]
    cases L with
    | zero => omega
    | succ k => exact hostWalk_endpoints_ne _ _ _ _ ha hD v
  have hCX : (exteriorWitnessRoster A u v (w.headD u) (w.getLastD v)).card≤D := by
    refine (Finset.card_le_card (t:=Finset.univ.filter
      (fun z=>A (w.headD u) z=true ∧ A (w.getLastD v) z=true)) ?_).trans
      (hCodeg _ _ hNe)
    intro t ht
    have h := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2.2.2.2⟩
  have hS₁ : |tipSign A u v (w.headD u)|=1 := by
    have hh := tipSign_sq A u v _ hX
    have ha' := sq_abs (tipSign A u v (w.headD u))
    nlinarith [abs_nonneg (tipSign A u v (w.headD u))]
  have hS₂ : |tipSign A u v (w.getLastD v)|=1 := by
    have hh := tipSign_sq A u v _ hY
    have ha' := sq_abs (tipSign A u v (w.getLastD v))
    nlinarith [abs_nonneg (tipSign A u v (w.getLastD v))]
  unfold globalTipWeight xorEndpoints tipPairWeight
  simp only [abs_mul,hS₁,hS₂,mul_one,one_mul]
  rw [exterior_codegree_card]
  have hC : ((exteriorWitnessRoster A u v (w.headD u) (w.getLastD v)).card:ℝ)≤D := by exact_mod_cast hCX
  refine le_trans (b:=((exteriorWitnessRoster A u v (w.headD u) (w.getLastD v)).card:ℝ)+|m|) ?_
    (add_le_add hC hM)
  simpa only [sub_eq_add_neg,abs_neg,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ)≤
    ((exteriorWitnessRoster A u v (w.headD u) (w.getLastD v)).card:ℝ))] using
    abs_add_le ((exteriorWitnessRoster A u v (w.headD u) (w.getLastD v)).card:ℝ) (-m)

theorem physicalNearDuplicates_from_cycles (A : V→V→Bool) (hA : ∀ x y,A x y=A y x)
    (hLoop : ∀ x,A x x=false) (hTri : triangleFreeBool A) (m : ℝ) (r D : ℕ) (Z : ℝ)
    (hM : |m|≤Z) (hCodeg : ∀ x y,x≠y →
      (Finset.univ.filter (fun z=>A x z=true ∧ A y z=true)).card≤D) :
    physicalNearDuplicates A m r≤
      ((D:ℝ)+Z)*((2*r+2)*((r+1)*(max D 1)^r)^3:ℕ)*
      ∑ u,∑ v,∑ k∈Finset.Icc 3 (2*r+2),((simpleCycleTailRoster (xorNeighborhood A u v) k).card:ℝ) := by
  unfold physicalNearDuplicates
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  exact nearPairDuplicateMass_cycle_bound A hA hLoop u v m r D ((D:ℝ)+Z)
    (add_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans hM))
    (fun z hz=>globalTipWeight_near_codegree_bound A u v m r D Z hM hCodeg z hz)
    (fun x=>actualXor_degree_le_codegree A hTri u v x D hCodeg)


theorem actualCommon_near_duplicates_budget {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (kept : StaticParityGraphType V k→Bool)
    (m : StaticParityGraphType V k→ℝ) (r D : ℕ) (Z B : ℝ) (hZ : 0≤Z)
    (hM : ∀ G,kept G=true→|m G|≤Z)
    (hD : ∀ G,kept G=true→∀ x y,x≠y →
      (Finset.univ.filter (fun z=>G.1 x z=true ∧ G.1 y z=true)).card≤D)
    (hCycle : staticCommonGatedMoment P kept (fullXorCycleTotal (Finset.Icc 3 (2*r+2)))≤B) :
    staticCommonGatedMoment P kept (fun G=>physicalNearDuplicates G.1 (m G) r)≤
      ((D:ℝ)+Z)*((2*r+2)*((r+1)*(max D 1)^r)^3:ℕ)*B := by
  let C := ((D:ℝ)+Z)*((2*r+2)*((r+1)*(max D 1)^r)^3:ℕ)
  have hC : 0≤C := by unfold C; positivity
  refine (staticCommonGatedMoment_mono P hP kept _
    (fun G=>C*fullXorCycleTotal (Finset.Icc 3 (2*r+2)) G) ?_).trans ?_
  · intro G hg
    exact physicalNearDuplicates_from_cycles G.1 G.2.1 G.2.2.1 G.2.2.2.1 (m G) r D Z
      (hM G hg) (hD G hg)
  · rw [staticCommonGatedMoment_mul]
    exact mul_le_mul_of_nonneg_left hCycle hC

theorem actualCommon_internal_chord_budget {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (kept : StaticParityGraphType V k→Bool)
    (L D : ℕ) (hL : 3≤L) (B : ℝ)
    (hD : ∀ G,kept G=true→∀ x y,x≠y →
      (Finset.univ.filter (fun z=>G.1 x z=true ∧ G.1 y z=true)).card≤D)
    (hCycle : staticCommonGatedMoment P kept (fullXorCycleTotal (Finset.Icc 3 (2*L+2)))≤B) :
    staticCommonGatedMoment P kept (fun G=>physicalStaleChordCount G.1 L)≤
      ((2*L+2)*((L+1)*(max D 1)^L)^2:ℕ)*B := by
  let C := ((2*L+2)*((L+1)*(max D 1)^L)^2:ℕ)
  refine (staticCommonGatedMoment_mono P hP kept _
    (fun G=>(C:ℝ)*fullXorCycleTotal (Finset.Icc 3 (2*L+2)) G) ?_).trans ?_
  · intro G hg
    simpa [C,fullXorCycleTotal] using physicalStaleChordCount_from_cycles G.1 G.2.1 G.2.2.1 L hL D
      (fun u v x=>actualXor_degree_le_codegree G.1 G.2.2.2.1 u v x D (hD G hg))
  · rw [staticCommonGatedMoment_mul]
    exact mul_le_mul_of_nonneg_left hCycle (Nat.cast_nonneg C)

theorem staticCommonGatedMoment_markov {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (kept : StaticParityGraphType V k→Bool)
    (f : StaticParityGraphType V k→ℝ) (hF : ∀ G,kept G=true→0≤f G)
    (t : ℝ) (ht : 0<t) :
    weightedTest (staticCommonMass P) (fun G=>kept G && decide (t≤f G))≤
      staticCommonGatedMoment P kept f/t := by
  apply (le_div_iff₀ ht).mpr
  unfold weightedTest staticCommonGatedMoment
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro G _
  have hW : 0≤staticCommonMass P G := le_min (hP G)
    (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  cases hG : kept G
  · simp [hG]
  · by_cases hE : t≤f G
    · simpa [hG,hE] using mul_le_mul_of_nonneg_left hE hW
    · simpa [hG,hE] using mul_nonneg hW (hF G hG)

end JSP960.BookPrivateCavity.SameM

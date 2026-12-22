module

public import BookPrivateCavitySameMReservoirSharpSizeGeometry
public import BookPrivateCavitySameMReservoirFixedMask
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Classical
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype (Sym2 V)]

omit [Fintype V] in
theorem blocked_host_mark_count (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False) :
    ((Finset.univ : Finset {f : Sym2 V // fullHostSite A sym f=true}).filter (fun f=>b f.1=true)).card =
      reservoirResidual A sym b := by
  let R := ((Finset.univ : Finset {f : Sym2 V // fullHostSite A sym f=true}).filter (fun f=>b f.1=true))
  change R.card = _
  rw [←Finset.card_image_of_injective R Subtype.val_injective]
  congr 1
  ext e
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    have hn : ¬f.1.IsDiag := by
      intro he
      have hr := physicalEndpoints_spec f.1
      rw [←hr,Sym2.mk_isDiag_iff] at he
      have ht := f.2
      conv at ht => lhs; rw [←hr]
      change A (physicalU f.1) (physicalV f.1)=true at ht
      change physicalU f.1=physicalV f.1 at he
      rw [he] at ht
      exact hTri _ _ _ ht ht ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,f.2⟩,(Finset.mem_filter.mp hf).2⟩
  · intro h
    obtain ⟨hh,hb⟩ := Finset.mem_filter.mp h
    exact Finset.mem_image.mpr ⟨⟨e,(Finset.mem_filter.mp hh).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,rfl⟩

theorem mask_count_upper_exp {K : Type*} [DecidableEq K] [Fintype K]
    (T : Finset K) (q : ℝ) (hq : 0≤q) (hq₁ : q≤1) (k : ℕ) :
    (∑ b : K→Bool, if k≤maskCard T b then maskWeight q b else 0) ≤
      Real.exp (2*T.card*q)/(2:ℝ)^k := by
  have h := mask_group_tail_exp T (fun x => {x}) q hq hq₁ 1 k
    (by simp) (by simp)
  have he (b : K→Bool) : maskGroupSuccess T (fun x=>{x}) b = T.filter (fun x=>b x=true) := by
    ext x; simp [maskGroupSuccess]
  simp only [he,pow_one] at h
  unfold maskCard
  exact h

theorem physical_blocked_extra_tail (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (d q R : ℝ) (hq : 0≤q) (hq₁ : q≤1) (hd : 0≤d)
    (hD : ∀v,degreeReal A v≤d)
    (hTri : ∀x y z,A x y=true → A x z=true → A y z=true → False) (k : ℕ) :
    maskBadMass q (fun b => (reservoirResidual A sym b:ℝ)≤R ∧
      k≤((physicalReservoir A sym b).filter (fun e=>e∈blockedFullSites A)).card)≤
        Real.exp (8*d*R*q)/(2:ℝ)^k := by
  let P := fun f : Sym2 V => fullHostSite A sym f=true
  let Host (x : {f // P f}→Bool) : ℕ := (Finset.univ.filter (fun f => x f=true)).card
  let test (x : {f // P f}→Bool) (y : {f // ¬P f}→Bool) : ℝ :=
    if (Host x:ℝ)≤R ∧ k≤maskCard (blockedReleased A sym x) y then 1 else 0
  have hN : 0≤Real.exp (8*d*R*q)/(2:ℝ)^k := by positivity
  calc
    _ ≤ ∑ b : Sym2 V→Bool, maskWeight q b*test (fun x=>b x.1) (fun y=>b y.1) := by
      refine Finset.sum_le_sum fun b _ => ?_
      dsimp only
      split
      · rename_i hb
        obtain ⟨hr,hk⟩ := hb
        have hR : (Host (fun x=>b x.1):ℝ)≤R := by
          change ((Finset.univ.filter (fun (x : {f // P f})=>b x.1=true)).card:ℝ)≤R
          rw [blocked_host_mark_count A sym b hTri]
          exact hr
        have hh := Finset.card_le_card (available_blocked_subset_released A sym b hTri)
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at hh
        have hM : k≤maskCard (blockedReleased A sym (fun x=>b x.1)) (fun y=>b y.1) := hk.trans hh
        unfold test
        rw [ite_eq_left ⟨hR,hM⟩,mul_one]
      · exact mul_nonneg (maskWeight_nonneg q hq hq₁ b) (by dsimp [test]; split <;> norm_num)
    _ = ∑ x : {f // P f}→Bool,∑ y : {f // ¬P f}→Bool,
        maskWeight q x*maskWeight q y*test x y := maskSplit_sum q P test
    _ = ∑ x : {f // P f}→Bool, maskWeight q x *
          (∑ y : {f // ¬P f}→Bool,maskWeight q y*test x y) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
    _ ≤ _ := by
      rw [← one_mul (Real.exp (8*d*R*q)/(2:ℝ)^k), ← maskWeight_total (K:={f // P f}) q, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (maskWeight_nonneg q hq hq₁ x)
      by_cases hx : (Host x:ℝ)≤R
      · have hD' := blocked_released_marked_count A sym x d hD
        have hR : ((blockedReleased A sym x).card:ℝ)≤4*d*R :=
          hD'.trans (mul_le_mul_of_nonneg_left hx (by positivity))
        have hh := mask_count_upper_exp (blockedReleased A sym x) q hq hq₁ k
        refine (le_trans ?_ hh).trans ?_
        · apply Finset.sum_le_sum
          intro y _
          unfold test
          by_cases hky : k≤maskCard (blockedReleased A sym x) y
          · rw [ite_eq_left ⟨hx,hky⟩,mul_one,ite_eq_left hky]
          · rw [ite_eq_right (fun h => hky h.2),mul_zero,ite_eq_right hky]
        · apply div_le_div_of_nonneg_right _ (by positivity)
          exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hR hq])
      · have he (y : {e // ¬P e}→Bool) : test x y=0 := by unfold test; exact ite_eq_right (fun h=>hx h.1)
        simpa only [he,mul_zero,Finset.sum_const_zero] using hN

theorem physical_sharp_available_of_checks (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (q ε : ℝ) (k : ℕ)
    (hTri : ∀x y z,A x y=true → A x z=true → A y z=true → False)
    (hZ : |(maskCard (freeFullSites A) b:ℝ)-q*(freeFullSites A).card|≤ε*(q*(freeFullSites A).card))
    (hK : ((physicalReservoir A sym b).filter (fun e => e∈blockedFullSites A)).card≤k) :
    let M := ((physicalReservoir A sym b).card:ℝ)
    let Z := ((freeFullSites A).card:ℝ)
    (1-ε)*q*Z≤M ∧ M≤(1+ε)*q*Z+k := by
  dsimp only
  let L := physicalReservoir A sym b
  let Z := (freeFullSites A).filter (fun e=>b e=true)
  let C := L.filter (fun e => e∈blockedFullSites A)
  have hSub : L ⊆ Z∪C := by
    intro e he
    have hr := (Finset.mem_filter.mp he).1
    have hB := (Finset.mem_filter.mp hr).2
    by_cases hz : ∃ z,A (physicalU e) z=true ∧ A (physicalV e) z=true
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB.1⟩,hz⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB.1⟩,hz⟩,hB.2⟩)
  have hLo := Finset.card_le_card (freeFull_compatible A sym b hTri)
  have hHi := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
  have hLo' : (Z.card:ℝ)≤L.card := by exact_mod_cast hLo
  have hHi' : (L.card:ℝ)≤Z.card+C.card := by exact_mod_cast hHi
  have hK' : (C.card:ℝ)≤k := by exact_mod_cast hK
  change |(Z.card:ℝ)-q*(freeFullSites A).card|≤_ at hZ
  obtain ⟨hZl,hZh⟩ := abs_le.mp hZ
  constructor <;> nlinarith

end JSP960.BookPrivateCavity.SameM.Reservoir


module

public import BookPrivateCavitySameMReservoirPhysicalSites
public import BookPrivateCavitySameMReservoirCrossUnion
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype (Sym2 V)]

noncomputable def physicalEndpoints (e : Sym2 V) : V×V :=
  Classical.choose (Sym2.inductionOn e (fun x y => ⟨(x,y),rfl⟩) : ∃ p : V×V,Sym2.mk p=e)

omit [Fintype V] [DecidableEq V] [Fintype (Sym2 V)] in
theorem physicalEndpoints_spec (e : Sym2 V) : Sym2.mk (physicalEndpoints e)=e := by
  unfold physicalEndpoints
  exact Classical.choose_spec (Sym2.inductionOn e (fun x y => ⟨(x,y),rfl⟩) : ∃ p : V×V,Sym2.mk p=e)

noncomputable def physicalU (e : Sym2 V) : V := (physicalEndpoints e).1
noncomputable def physicalV (e : Sym2 V) : V := (physicalEndpoints e).2

omit [Fintype V] [DecidableEq V] [Fintype (Sym2 V)] in
theorem endpoints_mk_cases (x y : V) :
    (physicalU (Sym2.mk (x,y))=x ∧ physicalV (Sym2.mk (x,y))=y) ∨
      (physicalU (Sym2.mk (x,y))=y ∧ physicalV (Sym2.mk (x,y))=x) := by
  rcases Sym2.mk_eq_mk_iff.mp (physicalEndpoints_spec (Sym2.mk (x,y))) with hh|hh
  · exact Or.inl ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  · exact Or.inr ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩

theorem physical_crossing_subset (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (S : Finset V)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False) :
    (cutMaskSites A S).filter (fun e=>b e=true) ⊆
      crossingSet (physicalReservoir A sym b) physicalU physicalV S := by
  intro e he
  have hL := actual_cross_subset_physical A sym b S hTri he
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  refine Finset.mem_filter.mpr ⟨hL,?_⟩
  rcases endpoints_mk_cases p.1 p.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inl ⟨h₁.symm ▸ hx,h₂.symm ▸ (Finset.mem_compl.mp hy)⟩
  · exact Or.inr ⟨h₂.symm ▸ hx,h₁.symm ▸ (Finset.mem_compl.mp hy)⟩

theorem physical_noncrossing_subset (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (S : Finset V)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False) :
    availableNoncross A sym S b ⊆
      physicalReservoir A sym b\crossingSet (physicalReservoir A sym b) physicalU physicalV S := by
  intro e he
  have hL := actual_noncross_subset_physical A sym b S hTri he
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
  have hx := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  refine Finset.mem_sdiff.mpr ⟨hL,?_⟩
  intro hCross
  have h := (Finset.mem_filter.mp hCross).2
  rcases endpoints_mk_cases p.1 p.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] at h
  all_goals
    rcases Finset.mem_union.mp hx with hh|hh
    · obtain ⟨hv,hw⟩ := Finset.mem_product.mp hh
      tauto
    · obtain ⟨hv,hw⟩ := Finset.mem_product.mp hh
      have hV := Finset.mem_compl.mp hv
      have hW := Finset.mem_compl.mp hw
      tauto

omit [Fintype (Sym2 V)] in
theorem physical_crossing_compl (L : Finset (Sym2 V)) (S : Finset V) :
    crossingSet L physicalU physicalV Sᶜ=crossingSet L physicalU physicalV S := by
  ext e
  simp only [crossingSet,Finset.mem_filter,Finset.mem_compl,not_not]
  tauto

theorem physical_crossing_guard (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (q : ℝ) (hq : 0≤q)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False)
    (hcut : ∀ S : Finset V, 0<S.card → S.card≤Fintype.card V/2 → ¬cutMaskBad A q S b) :
    ∀ S : Finset V, q*Fintype.card V/20*((min S.card (Fintype.card V-S.card):ℕ):ℝ) ≤
      ((crossingSet (physicalReservoir A sym b) physicalU physicalV S).card:ℝ) := by
  have hsmall (S : Finset V) (hS : S.card≤Fintype.card V/2) :
      q*Fintype.card V/20*(S.card:ℝ)≤
      ((crossingSet (physicalReservoir A sym b) physicalU physicalV S).card:ℝ) := by
    by_cases hzero : S.card=0
    · simp [hzero]
    · have hb := le_of_not_gt (hcut S (Nat.pos_of_ne_zero hzero) hS)
      have hcard := Finset.card_le_card (physical_crossing_subset A sym b S hTri)
      have hc : (maskCard (cutMaskSites A S) b:ℝ)≤
          ((crossingSet (physicalReservoir A sym b) physicalU physicalV S).card:ℝ) := by exact_mod_cast hcard
      have hsr : (S.card:ℝ)*2≤Fintype.card V := by exact_mod_cast (show S.card*2≤Fintype.card V by omega)
      have hprod := mul_nonneg (mul_nonneg hq (show (0:ℝ)≤S.card by positivity))
        (show (0:ℝ)≤(Fintype.card V:ℝ)/2-S.card by linarith)
      exact (show q*Fintype.card V/20*S.card ≤ q*S.card*(Fintype.card V-S.card)/10 by nlinarith).trans (hb.trans hc)
  intro S
  have hN : S.card ≤ Fintype.card V := Finset.card_le_univ _
  by_cases hS : S.card≤Fintype.card V/2
  · simpa [min_eq_left (show S.card≤Fintype.card V-S.card by omega)] using hsmall S hS
  · have hSc : Sᶜ.card≤Fintype.card V/2 := by rw [Finset.card_compl]; omega
    simpa [Finset.card_compl,min_eq_right (show Fintype.card V-S.card≤S.card by omega),physical_crossing_compl] using hsmall Sᶜ hSc

theorem physical_noncrossing_guard (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (q : ℝ)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False)
    (hnon : ∀ S : Finset V,q^2*(Fintype.card V:ℝ)^2/160≤(availableNoncross A sym S b).card) :
    ∀ S : Finset V, q^2*(Fintype.card V:ℝ)^2/160 ≤
      (((physicalReservoir A sym b)\crossingSet (physicalReservoir A sym b) physicalU physicalV S).card:ℝ) := by
  intro S
  have hh := Finset.card_le_card (physical_noncrossing_subset A sym b S hTri)
  exact (hnon S).trans (by exact_mod_cast hh)

end JSP960.BookPrivateCavity.SameM.Reservoir


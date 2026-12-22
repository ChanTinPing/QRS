module

public import BookPrivateCavitySameMReservoirPivot
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype (Sym2 V)]

def pivotTriangle (x y z : V) : Finset (Sym2 V) := insert (Sym2.mk x y) (pivotLegs x y z)

def physicalTriangleSites : Finset (Finset (Sym2 V)) :=
  ((Finset.univ : Finset (V×V×V)).filter (fun p =>
      p.1≠p.2.1 ∧ p.1≠p.2.2 ∧ p.2.1≠p.2.2)).image (fun p => pivotTriangle p.1 p.2.1 p.2.2)

omit [Fintype (Sym2 V)] in
theorem physicalTriangleSites_mem (C : Finset (Sym2 V)) :
    C∈physicalTriangleSites ↔ ∃ x y z : V,x≠y ∧ x≠z ∧ y≠z ∧ pivotTriangle x y z=C := by
  simp only [physicalTriangleSites,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Prod.exists,and_assoc]

omit [Fintype V] [Fintype (Sym2 V)] in
theorem pivotTriangle_swap_left (x y z : V) : pivotTriangle x y z=pivotTriangle y x z := by
  have h : Sym2.mk x y=Sym2.mk y x := Sym2.eq_swap
  simp only [pivotTriangle,pivotLegs,h]
  rw [Finset.pair_comm]

omit [Fintype V] [Fintype (Sym2 V)] in
theorem pivotTriangle_swap_right (x y z : V) : pivotTriangle x y z=pivotTriangle x z y := by
  have h : Sym2.mk y z=Sym2.mk z y := Sym2.eq_swap
  simp only [pivotTriangle,pivotLegs,h]
  ext e
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

omit [Fintype (Sym2 V)] in
theorem physicalTriangle_rooted (x y : V) (C : Finset (Sym2 V))
    (hC : C∈physicalTriangleSites) (hxy : Sym2.mk x y∈C) :
    ∃ z∈pivotThirds x y, pivotTriangle x y z=C := by
  have rotate (a b c : V) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
      (hE : pivotTriangle a b c=C) (h : Sym2.mk x y=Sym2.mk a b) :
      ∃ z∈pivotThirds x y, pivotTriangle x y z=C := by
    rcases (Sym2.mk_eq_mk_iff (p:=(x,y)) (q:=(a,b))).mp h with he|he
    · have ha : x=a := congrArg Prod.fst he
      have hb : y=b := congrArg Prod.snd he
      rw [ha,hb]
      exact ⟨c,by simp [pivotThirds,hac.symm,hbc.symm],hE⟩
    · have ha : x=b := congrArg Prod.fst he
      have hb : y=a := congrArg Prod.snd he
      rw [ha,hb]
      exact ⟨c,by simp [pivotThirds,hac.symm,hbc.symm],
        (pivotTriangle_swap_left _ _ _).trans hE⟩
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := (physicalTriangleSites_mem C).mp hC
  rw [←he] at hxy
  simp only [pivotTriangle,pivotLegs,Finset.mem_insert,Finset.mem_singleton] at hxy
  rcases hxy with hh|hh|hh
  · exact rotate a b c hab hac hbc he hh
  · exact rotate a c b hac hab hbc.symm ((pivotTriangle_swap_right _ _ _).trans he) hh
  · exact rotate b c a hbc hab.symm hac.symm
      ((pivotTriangle_swap_right _ _ _).trans ((pivotTriangle_swap_left _ _ _).trans he)) hh

noncomputable def fullExposedEdges (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) : Finset (Sym2 V) :=
  Finset.univ.filter (fun e=>fullHostSite A sym e=true ∧ b e=false)

noncomputable def fullMaskedEdges (b : Sym2 V→Bool) : Finset (Sym2 V) :=
  Finset.univ.filter (fun e=>¬e.IsDiag ∧ b e=true)

noncomputable def physicalReservoir (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) : Finset (Sym2 V) :=
  availablePositions physicalTriangleSites (fullExposedEdges A sym b) (fullMaskedEdges b)

theorem physical_host_triangle_free (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False) :
    Compatible physicalTriangleSites id (fullExposedEdges A sym b) := by
  intro C hC hs
  obtain ⟨x,y,z,_,_,_,rfl⟩ := (physicalTriangleSites_mem C).mp hC
  have he₁ : Sym2.mk x y∈pivotTriangle x y z := by simp [pivotTriangle]
  have he₂ : Sym2.mk x z∈pivotTriangle x y z := by simp [pivotTriangle,pivotLegs]
  have he₃ : Sym2.mk y z∈pivotTriangle x y z := by simp [pivotTriangle,pivotLegs]
  exact hTri x y z (Finset.mem_filter.mp (hs he₁)).2.1
    (Finset.mem_filter.mp (hs he₂)).2.1 (Finset.mem_filter.mp (hs he₃)).2.1

noncomputable def physicalBinaryWitness (A : V→V→Bool) (b : Sym2 V→Bool)
    (x y : V) : Finset V :=
  (pivotThirds x y).filter (fun z => A x z=true ∧ b (Sym2.mk y z)=true)

omit [Fintype (Sym2 V)] in
theorem physicalBinaryWitness_card (A : V→V→Bool) (b : Sym2 V→Bool) (x y : V) :
    (physicalBinaryWitness A b x y).card≤maskCard (binaryLegSites A x y) b := by
  have hi : Function.Injective (fun z : V => Sym2.mk y z) := by
    intro a b h
    rcases (Sym2.mk_eq_mk_iff (p:=(y,a)) (q:=(y,b))).mp h with hh|hh
    · exact congrArg Prod.snd hh
    · exact (congrArg Prod.snd hh).trans (congrArg Prod.fst hh)
  rw [←Finset.card_image_of_injective _ hi]
  apply Finset.card_le_card
  intro e he
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
  have h := (Finset.mem_filter.mp hz).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩,rfl⟩), h.2⟩

omit [Fintype (Sym2 V)] in
theorem binaryLegSites_sym (A : V→V→Bool) (x y : V) : binaryLegSites A y x=binaryLegSites A x y :=
  Finset.union_comm _ _

theorem physical_constraint_incident_bound (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (x y : V) :
    let F := fullExposedEdges A sym b
    let L := physicalReservoir A sym b
    incidence (reservoirTriangles physicalTriangleSites F L) (privateEdges F) (Sym2.mk x y) ≤
      2*maskCard (binaryLegSites A x y) b + (maskGroupSuccess (pivotThirds x y) (pivotLegs x y) b).card := by
  dsimp only
  let F := fullExposedEdges A sym b
  let L := physicalReservoir A sym b
  let R₁ := physicalBinaryWitness A b x y
  let R₂ := physicalBinaryWitness A b y x
  let R₃ := maskGroupSuccess (pivotThirds x y) (pivotLegs x y) b
  let f := pivotTriangle x y
  have hS : (reservoirTriangles physicalTriangleSites F L).filter
      (fun C => Sym2.mk x y∈privateEdges F C) ⊆ (R₁.image f ∪ R₂.image f) ∪ R₃.image f := by
    intro C hc
    obtain ⟨hC,hL⟩ := Finset.mem_filter.mp hc
    obtain ⟨hCT,hCF⟩ := Finset.mem_filter.mp hC
    have hp := Finset.mem_sdiff.mp hL
    have hpL : Sym2.mk x y∈L := (Finset.mem_union.mp (hCF hp.1)).resolve_left hp.2
    obtain ⟨z,hz,he⟩ := physicalTriangle_rooted x y C hCT hp.1
    have hza : Sym2.mk x z∈C := by rw [←he]; simp [pivotTriangle,pivotLegs]
    have hzb : Sym2.mk y z∈C := by rw [←he]; simp [pivotTriangle,pivotLegs]
    have hXa := Finset.mem_union.mp (hCF hza)
    have hYb := Finset.mem_union.mp (hCF hzb)
    have hBad (hXF : Sym2.mk x z∈F) (hYF : Sym2.mk y z∈F) : False :=
      (Finset.mem_filter.mp hpL).2 C hCT (by rw [←he,pivotTriangle,pivotLegs]; exact Finset.insert_subset (Finset.mem_insert_self _ _) (Finset.insert_subset (Finset.mem_insert_of_mem hXF) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hYF))))
    have hmark (e : Sym2 V) (hh : e∈L) : b e=true :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2.2
    have hfull (u v : V) (hh : Sym2.mk u v∈F) : A u v=true :=
      (Finset.mem_filter.mp hh).2.1
    rcases hXa with hXF|hXL <;> rcases hYb with hYF|hYL
    · exact (hBad hXF hYF).elim
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,hfull x z hXF,hmark _ hYL⟩,he⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      have hzz : z∈pivotThirds y x := by simpa [pivotThirds,and_comm] using hz
      exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hzz,hfull y z hYF,hmark _ hXL⟩,he⟩
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,?_⟩,he⟩
      intro e he
      simp only [pivotLegs,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl
      · exact hmark _ hXL
      · exact hmark _ hYL
  refine (Finset.card_le_card hS).trans ?_
  have h₁ := physicalBinaryWitness_card A b x y
  have h₂ := physicalBinaryWitness_card A b y x
  rw [binaryLegSites_sym] at h₂
  have h₃ : ((R₁.image f ∪ R₂.image f) ∪ R₃.image f).card≤R₁.card+R₂.card+R₃.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) Finset.card_image_le)
  change R₁.card≤maskCard (binaryLegSites A x y) b at h₁
  change R₂.card≤maskCard (binaryLegSites A x y) b at h₂
  change _ ≤ 2*maskCard (binaryLegSites A x y) b + R₃.card
  omega

theorem physical_available_mk_iff (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (x y : V)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False) :
    Sym2.mk x y∈physicalReservoir A sym b ↔ x≠y ∧ b (Sym2.mk x y)=true ∧
      ¬∃ z, frozenHost A sym b x z=true ∧ frozenHost A sym b y z=true := by
  let F := fullExposedEdges A sym b
  let e := Sym2.mk x y
  have hf (u v : V) : Sym2.mk u v∈F ↔ frozenHost A sym b u v=true := by
    simp [F,fullExposedEdges,frozenHost]
  constructor
  · intro h
    have ⟨hr,hC⟩ := Finset.mem_filter.mp h
    obtain ⟨hne,hm⟩ := (Finset.mem_filter.mp hr).2
    refine ⟨fun he => hne (Sym2.mk_isDiag_iff.mpr he),hm,?_⟩
    rintro ⟨z,hx,hy⟩
    have hi (u : V) : A u u≠true := fun h => hTri u u u h h h
    have hxz : x≠z := fun he => hi x (he ▸ (frozenHost_sub A sym b hx).1)
    have hyz : y≠z := fun he => hi y (he ▸ (frozenHost_sub A sym b hy).1)
    have hCT := (physicalTriangleSites_mem (pivotTriangle x y z)).mpr
      ⟨x,y,z,fun he => hne (Sym2.mk_isDiag_iff.mpr he),hxz,hyz,rfl⟩
    refine hC _ hCT ?_
    rw [pivotTriangle,pivotLegs]
    exact Finset.insert_subset (Finset.mem_insert_self _ _) (Finset.insert_subset
      (Finset.mem_insert_of_mem ((hf x z).mpr hx))
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem ((hf y z).mpr hy))))
  · rintro ⟨hxy,hm,hno⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun he => hxy (Sym2.mk_isDiag_iff.mp he),hm⟩,?_⟩
    intro C hC hCF
    have heC : e∈C := by
      by_contra hn
      refine physical_host_triangle_free A sym b hTri C hC ?_
      intro t ht
      exact (Finset.mem_insert.mp (hCF ht)).resolve_left (fun he => hn (show Sym2.mk x y∈C from he ▸ ht))
    obtain ⟨z,hz,hZ⟩ := physicalTriangle_rooted x y C hC heC
    have hzx := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzy := (Finset.mem_erase.mp hz).1
    have ha : Sym2.mk x z∈C := by rw [←hZ]; simp [pivotTriangle,pivotLegs]
    have hb : Sym2.mk y z∈C := by rw [←hZ]; simp [pivotTriangle,pivotLegs]
    have ha' : Sym2.mk x z≠e := by
      intro he
      rcases (Sym2.mk_eq_mk_iff (p:=(x,z)) (q:=(x,y))).mp he with he|he
      · exact hzy (congrArg Prod.snd he)
      · exact hxy (congrArg Prod.fst he)
    have hb' : Sym2.mk y z≠e := by
      intro he
      rcases (Sym2.mk_eq_mk_iff (p:=(y,z)) (q:=(x,y))).mp he with he|he
      · exact hxy (congrArg Prod.fst he).symm
      · exact hzx (congrArg Prod.snd he)
    exact hno ⟨z,(hf x z).mp ((Finset.mem_insert.mp (hCF ha)).resolve_left ha'),
      (hf y z).mp ((Finset.mem_insert.mp (hCF hb)).resolve_left hb')⟩

theorem actual_noncross_subset_physical (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (S : Finset V)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False) :
    availableNoncross A sym S b ⊆ physicalReservoir A sym b := by
  intro e he
  obtain ⟨hE,hB⟩ := Finset.mem_filter.mp he
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hE
  have ⟨hP,hN⟩ := Finset.mem_filter.mp hp
  exact (physical_available_mk_iff A sym b p.1 p.2 hTri).mpr ⟨(Finset.mem_filter.mp hP).2,hB,hN⟩

theorem actual_cross_subset_physical (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (S : Finset V)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False) :
    (cutMaskSites A S).filter (fun e=>b e=true) ⊆ physicalReservoir A sym b := by
  intro e he
  obtain ⟨hE,hB⟩ := Finset.mem_filter.mp he
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hE
  have ⟨hp,hN⟩ := Finset.mem_filter.mp hp
  have ⟨hx,hy⟩ := Finset.mem_product.mp hp
  have hxy : p.1≠p.2 := fun hh => (Finset.mem_compl.mp hy) (hh ▸ hx)
  refine (physical_available_mk_iff A sym b p.1 p.2 hTri).mpr ⟨hxy,hB,?_⟩
  rintro ⟨w,hw,hw'⟩
  exact hN ⟨w,(frozenHost_sub A sym b hw).1,(frozenHost_sub A sym b hw').1⟩

end JSP960.BookPrivateCavity.SameM.Reservoir


module

public import CodegreeMomentAssembly
public import RemovalProcess
@[expose] public section

/-!
# Seed bookkeeping for the relative upper bound on two books

Resources are the same sorted endpoint pairs used by `RemovalProcess`.
The disabling theorem works on exactly the successful real paths; in
particular it does not assert monotonicity of the terminal graph.
-/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

def edge (x y : ℕ) : Edge := (min x y, max x y)

theorem edge_comm (x y : ℕ) : edge x y = edge y x := by
  simp [edge, min_comm, max_comm]

theorem edge_of_le {x y : ℕ} (h : x ≤ y) : edge x y = (x,y) := by
  simp [edge,min_eq_left h,max_eq_right h]

theorem edge_eq_iff {x y u v : ℕ} :
    edge x y = edge u v ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  constructor
  · intro h
    rcases le_total x y with hxy | hyx <;> rcases le_total u v with huv | hvu
    · rw [edge_of_le hxy, edge_of_le huv] at h
      exact Or.inl (Prod.mk.inj h)
    · rw [edge_of_le hxy, edge_comm u v, edge_of_le hvu] at h
      exact Or.inr (Prod.mk.inj h)
    · rw [edge_comm x y, edge_of_le hyx, edge_of_le huv] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Or.inr ⟨rfl,rfl⟩
    · rw [edge_comm x y, edge_of_le hyx, edge_comm u v, edge_of_le hvu] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Or.inl ⟨rfl,rfl⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact edge_comm _ _

def faceEdges (t : Offer) : Finset Edge := t.edges.toFinset

def faceVerts (t : Offer) : Finset ℕ := {t.a,t.b,t.c}

@[simp] theorem mem_faceEdges {t : Offer} {e : Edge} :
    e ∈ faceEdges t ↔ e ∈ t.edges := by simp [faceEdges]

@[simp] theorem mem_faceVerts {t : Offer} {x : ℕ} :
    x ∈ faceVerts t ↔ x = t.a ∨ x = t.b ∨ x = t.c := by simp [faceVerts]

theorem faceEdges_card (t : Offer) : (faceEdges t).card = 3 := by
  rcases t with ⟨a,b,c,hab,hbc⟩
  simp [faceEdges, Offer.edges, ne_of_lt hab, ne_of_lt hbc, ne_of_gt hab]

theorem faceVerts_card (t : Offer) : (faceVerts t).card = 3 := by
  rcases t with ⟨a,b,c,hab,hbc⟩
  simp [faceVerts,ne_of_lt hab,ne_of_lt hbc,ne_of_lt (hab.trans hbc)]

theorem face_edge_endpoints {t : Offer} {e : Edge} (h : e ∈ faceEdges t) :
    e.1 ∈ faceVerts t ∧ e.2 ∈ faceVerts t := by
  simp [Offer.edges] at h
  rcases h with rfl | rfl | rfl <;> simp

theorem edge_mem_faceEdges_iff {t : Offer} {x y : ℕ} :
    edge x y ∈ faceEdges t ↔ x ∈ faceVerts t ∧ y ∈ faceVerts t ∧ x ≠ y := by
  rcases t with ⟨a,b,c,hab,hbc⟩
  have hac : a < c := hab.trans hbc
  simp only [mem_faceEdges,Offer.edges,List.mem_cons,mem_faceVerts]
  rw [← edge_of_le hab.le, ← edge_of_le hbc.le, ← edge_of_le hac.le]
  simp only [edge_eq_iff]
  aesop

theorem offer_eq_of_verts_eq {t u : Offer} (h : faceVerts t = faceVerts u) : t = u := by
  rcases t with ⟨a,b,c,hab,hbc⟩
  rcases u with ⟨d,e,f,hde,hef⟩
  have had : a ∈ faceVerts (⟨d,e,f,hde,hef⟩ : Offer) := h ▸ (by simp)
  have hda : d ∈ faceVerts (⟨a,b,c,hab,hbc⟩ : Offer) := h.symm ▸ (by simp)
  have hcf : c ∈ faceVerts (⟨d,e,f,hde,hef⟩ : Offer) := h ▸ (by simp)
  have hfc : f ∈ faceVerts (⟨a,b,c,hab,hbc⟩ : Offer) := h.symm ▸ (by simp)
  simp only [mem_faceVerts] at had hda hcf hfc
  have h1 : a = d := by omega
  have h2 : c = f := by omega
  subst d
  subst f
  have hbe : b ∈ faceVerts (⟨a,e,c,hde,hef⟩ : Offer) := h ▸ (by simp)
  simp only [mem_faceVerts] at hbe
  have h3 : b = e := by omega
  subst e
  rfl

/-- The actual deterministic priority filter for all planted wedge closures. -/
def enabled (seed : Finset Edge) (t : Offer) : Bool :=
  decide ((faceEdges t ∩ seed).card < 2)

def survives (seed : Finset Edge) (g : Graph) : Prop := ∀ e ∈ seed, e ∈ g

theorem disable_preserves_real_positive (seed : Finset Edge) (g : Graph)
    (order : List Offer) (hg : g.Nodup)
    (h : survives seed (scan g order).1) :
    scan g (order.filter (enabled seed)) = scan g order := by
  apply scan_filter_of_targets_survive order g hg (· ∈ seed) (enabled seed) _ h
  intro t ht
  have h2 : 2 ≤ (faceEdges t ∩ seed).card := by
    have hh : 1 < (faceEdges t ∩ seed).card := by simpa [enabled] using ht
    omega
  obtain ⟨e,he⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h2)
  exact ⟨e,mem_faceEdges.mp (Finset.mem_inter.mp he).1,(Finset.mem_inter.mp he).2⟩


theorem seeded_triangle_impossible (seed : Finset Edge) (g : Graph) (order : List Offer)
    (hg : g.Nodup) (hexhaust : ∀ t, Eligible g t → t ∈ order) (t : Offer)
    (ht : faceEdges t ⊆ seed) :
    ¬survives seed (scan g order).1 := by
  intro h
  have hLive : Eligible (scan g order).1 t :=
    eligible_iff_edges.mpr (fun e he => h e (ht (mem_faceEdges.mpr he)))
  have hInit : Eligible g t :=
    eligible_iff_edges.mpr (fun e he => mem_of_mem_scan _ _ (eligible_iff_edges.mp hLive e he))
  exact no_scanned_offer_eligible order g hg t (hexhaust t hInit) hLive

theorem third_vertex {t : Offer} {x y : ℕ} (hx : x ∈ faceVerts t) (hy : y ∈ faceVerts t)
    (hne : x ≠ y) :
    ∃ z ∈ faceVerts t, z ≠ x ∧ z ≠ y ∧ faceVerts t = {x,y,z} := by
  classical
  have hSub : ({x,y} : Finset ℕ) ⊆ faceVerts t := by
    intro v hv
    simp at hv
    rcases hv with rfl | rfl <;> assumption
  have hcard : ((faceVerts t) \ {x,y}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hSub, faceVerts_card]
    simp [hne]
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < ((faceVerts t) \ {x,y}).card)
  obtain ⟨hzt,hzs⟩ := Finset.mem_sdiff.mp hz
  have hzs' : z ≠ x ∧ z ≠ y := by simpa using hzs
  refine ⟨z,hzt,hzs'.1,hzs'.2,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    simp at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  · rw [faceVerts_card]
    simp [hne, Ne.symm hzs'.1, Ne.symm hzs'.2]

theorem faceEdges_eq_of_three {t : Offer} {x y z : ℕ} (hx : x ∈ faceVerts t)
    (hy : y ∈ faceVerts t) (hz : z ∈ faceVerts t)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    faceEdges t = {edge x y,edge x z,edge y z} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    simp at he
    rcases he with rfl | rfl | rfl <;>
      exact edge_mem_faceEdges_iff.mpr ⟨by assumption,by assumption,by assumption⟩
  · rw [faceEdges_card]
    have h₁ : edge x y ≠ edge x z := by simp [edge_eq_iff,hyz,hxz]
    have h₂ : edge x y ≠ edge y z := by
      intro h
      rcases edge_eq_iff.mp h with h | h
      · exact hxy h.1
      · exact hxz h.1
    have h₃ : edge x z ≠ edge y z := by simp [edge_eq_iff,hxy,hxz]
    simp [h₁,h₂,h₃]

theorem disable_card_le_square (seed : Finset Edge) (offers : Finset Offer) :
    (offers.filter (fun t => enabled seed t = false)).card ≤ seed.card ^ 2 := by
  classical
  let D := offers.filter (fun t => enabled seed t = false)
  have nondeg (t : Offer) (e : Edge) (he : e ∈ faceEdges t) : e.1 ≠ e.2 := by
    simp [Offer.edges] at he
    rcases he with rfl | rfl | rfl
    · exact t.ab.ne
    · exact t.bc.ne
    · exact (t.ab.trans t.bc).ne
  have union_eq (t : Offer) {e f : Edge} (he : e ∈ faceEdges t) (hf : f ∈ faceEdges t)
      (hne : e ≠ f) : ({e.1,e.2,f.1,f.2} : Finset ℕ) = faceVerts t := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      obtain ⟨he₁,he₂⟩ := face_edge_endpoints he
      obtain ⟨hf₁,hf₂⟩ := face_edge_endpoints hf
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    · rw [faceVerts_card]
      have eOrder : e.1 < e.2 := by
        simp [Offer.edges] at he
        rcases he with rfl | rfl | rfl
        · exact t.ab
        · exact t.bc
        · exact t.ab.trans t.bc
      have fOrder : f.1 < f.2 := by
        simp [Offer.edges] at hf
        rcases hf with rfl | rfl | rfl
        · exact t.ab
        · exact t.bc
        · exact t.ab.trans t.bc
      have hSet : ({e.1,e.2} : Finset ℕ) ⊆ {e.1,e.2,f.1,f.2} := by
        intro v hv
        simp at hv ⊢
        aesop
      have hCard : ({e.1,e.2} : Finset ℕ).card = 2 := by simp [nondeg t e he]
      have hproper : ({e.1,e.2} : Finset ℕ) ⊂ {e.1,e.2,f.1,f.2} := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hSet,?_⟩
        intro heq
        have hf₁ : f.1 ∈ ({e.1,e.2} : Finset ℕ) := heq.symm ▸ (by simp)
        have hf₂ : f.2 ∈ ({e.1,e.2} : Finset ℕ) := heq.symm ▸ (by simp)
        simp only [Finset.mem_insert,Finset.mem_singleton] at hf₁ hf₂
        have h₁ : e.1 = f.1 := by omega
        have h₂ : e.2 = f.2 := by omega
        exact hne (Prod.ext h₁ h₂)
      have hLt := Finset.card_lt_card hproper
      omega
  have select (t : Offer) (ht : t ∈ D) :
      ∃ e ∈ faceEdges t ∩ seed, ∃ f ∈ faceEdges t ∩ seed, e ≠ f := by
    have h2 : 1 < (faceEdges t ∩ seed).card := by
      simpa [enabled] using (Finset.mem_filter.mp ht).2
    exact Finset.one_lt_card.mp h2
  choose e he f hf hne using select
  have hCard := Finset.card_le_card_of_injOn (s := D) (t := seed ×ˢ seed)
    (fun t => if ht : t ∈ D then (e t ht,f t ht) else ((0,0),(0,0))) ?_ ?_
  · simpa [D,Finset.card_product,pow_two] using hCard
  · intro t ht
    have hs : e t ht ∈ seed ∧ f t ht ∈ seed :=
      ⟨(Finset.mem_inter.mp (he t ht)).2, (Finset.mem_inter.mp (hf t ht)).2⟩
    change t ∈ D at ht
    change (if hm : t ∈ D then (e t hm, f t hm) else ((0,0),(0,0))) ∈ (seed ×ˢ seed)
    rw [dite_eq_left ht]
    exact Finset.mem_product.mpr hs
  · intro t ht u hu hEq
    change t ∈ D at ht
    change u ∈ D at hu
    simp only [dite_eq_left ht,dite_eq_left hu,Prod.mk.injEq] at hEq
    apply offer_eq_of_verts_eq
    rw [← union_eq t (Finset.mem_inter.mp (he t ht)).1 (Finset.mem_inter.mp (hf t ht)).1
        (hne t ht), ← union_eq u (Finset.mem_inter.mp (he u hu)).1
        (Finset.mem_inter.mp (hf u hu)).1 (hne u hu), hEq.1, hEq.2]


/-- The geometrical part of an enrollment transcript. Initial labels have
rank zero and can be shared by arbitrarily many seeds. Positive ranks are
unique. Every ordinary non-seed edge from an older to a newer label uses
one of the newer label's actual two backwards slots. -/
structure Enrollment where
  seed : Finset Edge
  ordinary : Finset Edge
  extra : Finset Edge
  rank : ℕ → ℕ
  parents : ℕ → Finset ℕ
  seedOrdinary : seed ⊆ ordinary
  disjoint : Disjoint ordinary extra
  seedInitial : ∀ e ∈ seed, rank e.1 = 0 ∧ rank e.2 = 0
  ordinaryCanonical : ∀ e ∈ ordinary, e.1 < e.2
  ordinaryShape : ∀ x y, edge x y ∈ ordinary → edge x y ∈ seed ∨
    (rank x < rank y ∧ x ∈ parents y) ∨ (rank y < rank x ∧ y ∈ parents x)
  uniqueRank : ∀ x y, 0 < rank x → rank x = rank y → x = y
  parentBound : ∀ x, (parents x).card ≤ 2

def Enrollment.birthFace (E : Enrollment) (t : Offer) : Prop :=
  ∃ z ∈ faceVerts t, 0 < E.rank z ∧ faceVerts t = insert z (E.parents z)

def Enrollment.admitted (E : Enrollment) (t : Offer) : Prop :=
  faceEdges t ⊆ E.ordinary ∪ E.extra ∧ enabled E.seed t = true

private theorem seed_mem_if_equal_rank {E : Enrollment} {x y : ℕ}
    (h : edge x y ∈ E.ordinary) (hxy : E.rank x = E.rank y) :
    edge x y ∈ E.seed := by
  rcases E.ordinaryShape x y h with h' | h' | h'
  · exact h'
  · omega
  · omega

private theorem parent_mem_if_strict {E : Enrollment} {x y : ℕ}
    (h : edge x y ∈ E.ordinary) (hxy : E.rank x < E.rank y) :
    x ∈ E.parents y := by
  rcases E.ordinaryShape x y h with h' | h' | h'
  · have hr := E.seedInitial _ h'
    have hh : E.rank x = 0 ∧ E.rank y = 0 := by
      rcases le_total x y with h | h
      · simpa only [edge_of_le h] using hr
      · rw [edge_comm,edge_of_le h] at hr
        exact hr.symm
    omega
  · exact h'.2
  · omega

private theorem birth_of_latest {E : Enrollment} {t : Offer} {x y z : ℕ}
    (hx : x ∈ faceVerts t) (hy : y ∈ faceVerts t) (hz : z ∈ faceVerts t)
    (hne : x ≠ y) (hxz : E.rank x < E.rank z) (hyz : E.rank y < E.rank z)
    (hox : edge x z ∈ E.ordinary) (hoy : edge y z ∈ E.ordinary) :
    E.birthFace t := by
  have hParent : ({x,y} : Finset ℕ) ⊆ E.parents z := by
    intro w hw
    simp at hw
    rcases hw with rfl | rfl
    · exact parent_mem_if_strict hox hxz
    · exact parent_mem_if_strict hoy hyz
  have hEq : ({x,y} : Finset ℕ) = E.parents z := by
    apply Finset.eq_of_subset_of_card_le hParent
    simpa [hne] using E.parentBound z
  refine ⟨z,hz,by omega,?_⟩
  rw [← hEq]
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · rw [faceVerts_card]
    simp [hne,show z ≠ x by rintro rfl; omega,show z ≠ y by rintro rfl; omega]

/-- A non-birth admitted triangle cannot be made solely of ordinary
resources. This holds without requiring bounded initial degrees. -/
theorem exceptional_has_extra {E : Enrollment} {t : Offer}
    (ht : E.admitted t) (hBirth : ¬E.birthFace t) :
    ∃ e ∈ faceEdges t, e ∈ E.extra := by
  by_contra! h
  have ho : faceEdges t ⊆ E.ordinary := by
    intro e he
    exact (Finset.mem_union.mp (ht.1 he)).resolve_right (h _ he)
  have hAB : edge t.a t.b ∈ E.ordinary := ho (edge_mem_faceEdges_iff.mpr
      ⟨by simp,by simp,t.ab.ne⟩)
  have hBC : edge t.b t.c ∈ E.ordinary := ho (edge_mem_faceEdges_iff.mpr
      ⟨by simp,by simp,t.bc.ne⟩)
  have hAC : edge t.a t.c ∈ E.ordinary := ho (edge_mem_faceEdges_iff.mpr
      ⟨by simp,by simp,(t.ab.trans t.bc).ne⟩)
  by_cases hAll : E.rank t.a = 0 ∧ E.rank t.b = 0 ∧ E.rank t.c = 0
  · have hSeed : faceEdges t ⊆ E.seed := by
      rw [faceEdges_eq_of_three (x := t.a) (y := t.b) (z := t.c)
        (by simp) (by simp) (by simp) t.ab.ne (t.ab.trans t.bc).ne t.bc.ne]
      intro e he
      simp at he
      rcases he with rfl | rfl | rfl
      · exact seed_mem_if_equal_rank hAB (hAll.1.trans hAll.2.1.symm)
      · exact seed_mem_if_equal_rank hAC (hAll.1.trans hAll.2.2.symm)
      · exact seed_mem_if_equal_rank hBC (hAll.2.1.trans hAll.2.2.symm)
    have hCard : (faceEdges t ∩ E.seed).card = 3 := by
      rw [Finset.inter_eq_left.mpr hSeed,faceEdges_card]
    have hen := ht.2
    simp [enabled,hCard] at hen
  · have hABne : 0 < E.rank t.a → E.rank t.a ≠ E.rank t.b := by
      intro hPos hEq
      exact t.ab.ne (E.uniqueRank _ _ hPos hEq)
    have hACne : 0 < E.rank t.a → E.rank t.a ≠ E.rank t.c := by
      intro hPos hEq
      exact (t.ab.trans t.bc).ne (E.uniqueRank _ _ hPos hEq)
    have hBCne : 0 < E.rank t.b → E.rank t.b ≠ E.rank t.c := by
      intro hPos hEq
      exact t.bc.ne (E.uniqueRank _ _ hPos hEq)
    have hLatest : (E.rank t.a < E.rank t.c ∧ E.rank t.b < E.rank t.c) ∨
        (E.rank t.a < E.rank t.b ∧ E.rank t.c < E.rank t.b) ∨
        (E.rank t.b < E.rank t.a ∧ E.rank t.c < E.rank t.a) := by omega
    rcases hLatest with hl | hl | hl
    · exact hBirth (birth_of_latest (x := t.a) (y := t.b) (z := t.c)
        (by simp) (by simp) (by simp) t.ab.ne hl.1 hl.2 hAC hBC)
    · exact hBirth (birth_of_latest (x := t.a) (y := t.c) (z := t.b)
        (by simp) (by simp) (by simp) ((t.ab.trans t.bc).ne) hl.1 hl.2 hAB
        (edge_comm t.b t.c ▸ hBC))
    · exact hBirth (birth_of_latest (x := t.b) (y := t.c) (z := t.a)
        (by simp) (by simp) (by simp) t.bc.ne hl.1 hl.2
        (edge_comm t.a t.b ▸ hAB) (edge_comm t.a t.c ▸ hAC))

/-- If an enabled exceptional face has exactly one extra resource, its
third vertex is one of the two backwards neighbors of the later extra
endpoint. In particular, the potential multiplicity from shared initial
hubs has been removed by the planted-wedge filter. -/
theorem one_extra_backwards {E : Enrollment} {t : Offer} {x y z : ℕ}
    (hx : x ∈ faceVerts t) (hy : y ∈ faceVerts t) (hz : z ∈ faceVerts t)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hRank : E.rank x ≤ E.rank y)
    (hEnabled : enabled E.seed t = true) (hBirth : ¬E.birthFace t)
    (ho₁ : edge x z ∈ E.ordinary) (ho₂ : edge y z ∈ E.ordinary) :
    z ∈ E.parents y := by
  by_cases hLess : E.rank z < E.rank y
  · exact parent_mem_if_strict (edge_comm y z ▸ ho₂) hLess
  by_cases hGreater : E.rank y < E.rank z
  · exact (hBirth (birth_of_latest hx hy hz hxy (hRank.trans_lt hGreater) hGreater ho₁ ho₂)).elim
  have hSame : E.rank y = E.rank z := by omega
  have hz0 : E.rank z = 0 := by
    by_contra! hp
    exact hyz (E.uniqueRank y z (by omega) hSame)
  have hy0 : E.rank y = 0 := by omega
  have hx0 : E.rank x = 0 := by omega
  have hs₁ := seed_mem_if_equal_rank ho₁ (hx0.trans hz0.symm)
  have hs₂ := seed_mem_if_equal_rank ho₂ (hy0.trans hz0.symm)
  have hne : edge x z ≠ edge y z := by simp [edge_eq_iff,hxy,hxz]
  have hsA : edge x z ∈ faceEdges t ∩ E.seed :=
    Finset.mem_inter.mpr ⟨edge_mem_faceEdges_iff.mpr ⟨hx,hz,hxz⟩,hs₁⟩
  have hsB : edge y z ∈ faceEdges t ∩ E.seed :=
    Finset.mem_inter.mpr ⟨edge_mem_faceEdges_iff.mpr ⟨hy,hz,hyz⟩,hs₂⟩
  have hTwo : 1 < (faceEdges t ∩ E.seed).card :=
    Finset.one_lt_card.mpr ⟨_,hsA,_,hsB,hne⟩
  have hlt : (faceEdges t ∩ E.seed).card < 2 := by simpa [enabled] using hEnabled
  omega

noncomputable def oneExtraFaces (E : Enrollment) (offers : Finset Offer) (e : Edge) :
    Finset Offer := by
  classical
  exact offers.filter (fun t => e ∈ faceEdges t ∧ faceEdges t \ {e} ⊆ E.ordinary ∧
    enabled E.seed t = true ∧ ¬E.birthFace t)

theorem one_extra_faces_card (E : Enrollment) (offers : Finset Offer) (x y : ℕ) :
    (oneExtraFaces E offers (edge x y)).card ≤ 2 := by
  classical
  wlog hRank : E.rank x ≤ E.rank y generalizing x y
  · rw [edge_comm x y]
    exact this y x (by omega)
  let F := oneExtraFaces E offers (edge x y)
  have select (t : Offer) (ht : t ∈ F) :
      ∃ z ∈ E.parents y, faceVerts t = {x,y,z} := by
    have hh := (Finset.mem_filter.mp ht).2
    obtain ⟨hx,hy,hxy⟩ := edge_mem_faceEdges_iff.mp hh.1
    obtain ⟨z,hz,hzx,hzy,hSet⟩ := third_vertex hx hy hxy
    have hxz := Ne.symm hzx
    have hyz := Ne.symm hzy
    have hox : edge x z ∈ E.ordinary :=
      hh.2.1 (Finset.mem_sdiff.mpr ⟨edge_mem_faceEdges_iff.mpr ⟨hx,hz,hxz⟩,
        by simp [edge_eq_iff,hxy,hzy]⟩)
    have hoy : edge y z ∈ E.ordinary :=
      hh.2.1 (Finset.mem_sdiff.mpr ⟨edge_mem_faceEdges_iff.mpr ⟨hy,hz,hyz⟩,
        by simp [edge_eq_iff,Ne.symm hxy,hzx]⟩)
    exact ⟨z,one_extra_backwards hx hy hz hxy hxz hyz hRank hh.2.2.1 hh.2.2.2 hox hoy,hSet⟩
  choose z hz hVerts using select
  have hCard := Finset.card_le_card_of_injOn (s := F) (t := E.parents y)
    (fun t => if ht : t ∈ F then z t ht else 0) ?_ ?_
  · exact hCard.trans (E.parentBound y)
  · intro t ht
    change t ∈ F at ht
    simp [ht,hz t ht]
  · intro t ht u hu huv
    change t ∈ F at ht
    change u ∈ F at hu
    simp only [dite_eq_left ht,dite_eq_left hu] at huv
    apply offer_eq_of_verts_eq
    rw [hVerts t ht,hVerts u hu,huv]


open scoped BigOperators

/-- Every endpoint of an extra resource, counted once even if shared. -/
def extraSupport (extra : Finset Edge) : Finset ℕ :=
  extra.biUnion fun e => {e.1,e.2}

def within (U : Finset ℕ) (resources : Finset Edge) : Finset Edge :=
  resources.filter fun e => e.1 ∈ U ∧ e.2 ∈ U

theorem extraSupport_card_le (extra : Finset Edge) :
    (extraSupport extra).card ≤ 2*extra.card := by
  unfold extraSupport
  calc
    _ ≤ ∑ e ∈ extra, ({e.1,e.2} : Finset ℕ).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ extra, 2 := by
      refine Finset.sum_le_sum (fun e _ => ?_)
      calc
        _ ≤ ({e.2} : Finset ℕ).card + 1 := Finset.card_insert_le e.1 {e.2}
        _ = 2 := by simp
    _ = 2*extra.card := by simp [mul_comm]

private theorem vertex_mem_extraSupport {extra : Finset Edge} {x y : ℕ}
    (h : edge x y ∈ extra) : x ∈ extraSupport extra ∧ y ∈ extraSupport extra := by
  rcases le_total x y with hl | hl
  · rw [edge_of_le hl] at h
    exact ⟨Finset.mem_biUnion.mpr ⟨(x,y),h,by simp⟩,
      Finset.mem_biUnion.mpr ⟨(x,y),h,by simp⟩⟩
  · rw [edge_comm x y,edge_of_le hl] at h
    exact ⟨Finset.mem_biUnion.mpr ⟨(y,x),h,by simp⟩,
      Finset.mem_biUnion.mpr ⟨(y,x),h,by simp⟩⟩

/-- Two extras force both endpoints of any ordinary resource in this
face into the extra-support set. No bound on exceptional *faces* is
asserted here; only on distinct contacted ordinary resources. -/
theorem two_extra_contact_within {E : Enrollment} {t : Offer} {e : Edge}
    (he : e ∈ faceEdges t) (ho : e ∈ E.ordinary)
    (hTwo : 2 ≤ (faceEdges t ∩ E.extra).card) :
    e ∈ within (extraSupport E.extra) E.ordinary := by
  have hOff : e ∉ E.extra := fun h => Finset.disjoint_left.mp E.disjoint ho h
  have hDir : e.1 < e.2 := by
    simp [Offer.edges] at he
    rcases he with rfl | rfl | rfl
    · exact t.ab
    · exact t.bc
    · exact t.ab.trans t.bc
  obtain ⟨h1,h2⟩ := face_edge_endpoints he
  obtain ⟨z,hz,hzx,hzy,_⟩ := third_vertex h1 h2 hDir.ne
  have hEdges := faceEdges_eq_of_three h1 h2 hz hDir.ne hzx.symm hzy.symm
  have hEq : edge e.1 e.2 = e := by
    rw [edge_of_le hDir.le]
  rw [hEq] at hEdges
  obtain ⟨f,hf,g,hg,hne⟩ := Finset.one_lt_card.mp (show 1 < (faceEdges t ∩ E.extra).card by omega)
  have hf' := (Finset.mem_inter.mp hf).1
  have hg' := (Finset.mem_inter.mp hg).1
  rw [hEdges] at hf' hg'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf' hg'
  have hfne : f ≠ e := fun h => hOff (h ▸ (Finset.mem_inter.mp hf).2)
  have hgne : g ≠ e := fun h => hOff (h ▸ (Finset.mem_inter.mp hg).2)
  have hUses : edge e.1 z ∈ E.extra ∧ edge e.2 z ∈ E.extra := by
    rcases hf'.resolve_left hfne with hfEq | hfEq <;>
      rcases hg'.resolve_left hgne with hgEq | hgEq
    · exact (hne (hfEq.trans hgEq.symm)).elim
    · exact ⟨hfEq ▸ (Finset.mem_inter.mp hf).2,hgEq ▸ (Finset.mem_inter.mp hg).2⟩
    · exact ⟨hgEq ▸ (Finset.mem_inter.mp hg).2,hfEq ▸ (Finset.mem_inter.mp hf).2⟩
    · exact (hne (hfEq.trans hgEq.symm)).elim
  exact Finset.mem_filter.mpr ⟨ho,(vertex_mem_extraSupport hUses.1).1,
    (vertex_mem_extraSupport hUses.2).1⟩

theorem ordinary_within_card (E : Enrollment) (U : Finset ℕ) (a : ℕ)
    (hSparse : (within U E.seed).card ≤ a*U.card) :
    (within U E.ordinary).card ≤ (a+2)*U.card := by
  let Back := U.biUnion fun y => (E.parents y).image (edge y)
  have hSub : within U E.ordinary ⊆ within U E.seed ∪ Back := by
    intro e he
    obtain ⟨ho,h1,h2⟩ := Finset.mem_filter.mp he
    have hCanon := E.ordinaryCanonical e ho
    have heq : edge e.1 e.2 = e := by rw [edge_of_le hCanon.le]
    rcases E.ordinaryShape e.1 e.2 (heq.symm ▸ ho) with hs | hs | hs
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heq ▸ hs,h1,h2⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨e.2,h2,Finset.mem_image.mpr
        ⟨e.1,hs.2,(edge_comm e.2 e.1).trans heq⟩⟩
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨e.1,h1,Finset.mem_image.mpr
        ⟨e.2,hs.2,heq⟩⟩
  have hBack : Back.card ≤ 2*U.card := by
    calc
      _ ≤ ∑ y ∈ U, ((E.parents y).image (edge y)).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ U, 2 := Finset.sum_le_sum fun y _ =>
        Finset.card_image_le.trans (E.parentBound y)
      _ = 2*U.card := by simp [mul_comm]
  calc
    _ ≤ (within U E.seed ∪ Back).card := Finset.card_le_card hSub
    _ ≤ (within U E.seed).card + Back.card := Finset.card_union_le ..
    _ ≤ (a+2)*U.card := by rw [add_mul]; exact Nat.add_le_add hSparse hBack

theorem two_extra_contacts_card (E : Enrollment) (offers : Finset Offer) (a : ℕ)
    (hSparse : ∀ U, (within U E.seed).card ≤ a*U.card) :
    ((offers.filter (fun t => 2 ≤ (faceEdges t ∩ E.extra).card)).biUnion
      (fun t => faceEdges t ∩ E.ordinary)).card ≤ 2*(a+2)*E.extra.card := by
  classical
  have hSub : ((offers.filter (fun t => 2 ≤ (faceEdges t ∩ E.extra).card)).biUnion
      (fun t => faceEdges t ∩ E.ordinary)) ⊆ within (extraSupport E.extra) E.ordinary := by
    intro e he
    obtain ⟨t,ht,h⟩ := Finset.mem_biUnion.mp he
    exact two_extra_contact_within (Finset.mem_inter.mp h).1 (Finset.mem_inter.mp h).2
      (Finset.mem_filter.mp ht).2
  calc
    _ ≤ (within (extraSupport E.extra) E.ordinary).card := Finset.card_le_card hSub
    _ ≤ (a+2)*(extraSupport E.extra).card := ordinary_within_card E _ a (hSparse _)
    _ ≤ 2*(a+2)*E.extra.card := by
      calc
        _ ≤ (a+2)*(2*E.extra.card) := Nat.mul_le_mul_left _ (extraSupport_card_le _)
        _ = _ := by ring



/-- At most four ordinary contacts per extra come from one-extra faces
(two faces and two other edges in each). -/
theorem one_extra_contacts_card (E : Enrollment) (offers : Finset Offer)
    (hCanon : ∀ e ∈ E.extra, e.1 < e.2) :
    (E.extra.biUnion (fun e =>
      (oneExtraFaces E offers e).biUnion (fun t => faceEdges t \ {e}))).card ≤
      4*E.extra.card := by
  classical
  calc
    _ ≤ ∑ e ∈ E.extra,
        ((oneExtraFaces E offers e).biUnion (fun t => faceEdges t \ {e})).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ E.extra, 4 := by
      apply Finset.sum_le_sum
      intro e he
      have hCard : (oneExtraFaces E offers e).card ≤ 2 := by
        simpa [edge_of_le (hCanon e he).le] using one_extra_faces_card E offers e.1 e.2
      calc
        _ ≤ ∑ t ∈ oneExtraFaces E offers e, (faceEdges t \ {e}).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ oneExtraFaces E offers e, 2 := by
          apply Finset.sum_le_sum
          intro t ht
          have hm := (Finset.mem_filter.mp ht).2.1
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hm),faceEdges_card]
          simp
        _ = 2 * (oneExtraFaces E offers e).card := by simp [mul_comm]
        _ ≤ 4 := by omega
    _ = 4*E.extra.card := by simp [mul_comm]


end JSP960.BookJointSurvival


module

public import CriticalQueryTrueResidualSimplePathsNativeRankLaw
public import CriticalQueryTrueResidualSimplePathsSeedRankZero
public import CriticalQueryTrueResidualSimplePathsJointAbort
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.Reference CriticalQuery.FixedSample
open TerminalInvariants RemovalProcess BookJointSurvival BookPrivateCavity
open BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors OwnerLedger
open scoped Classical
noncomputable section
variable {g : Graph} {os : List Offer} {L N : ℕ}
local instance : DecidableEq Offer := Classical.decEq _

def p3PhysicalSeedPool (N : ℕ) (g : Graph) (x z : Fin N) : Finset (Fin N×Fin N) :=
  (residualSimpleThreeSeedRoster (degreePhysicalGraph N g) x z).filter
    (fun a=>¬(degreePhysicalGraph N g).Adj x a.1 ∧ ¬(degreePhysicalGraph N g).Adj z a.2)

def p3PhysicalFocus (g : Graph) (x z : Fin N) (a : Fin N×Fin N) (i : Fin 3) : Finset (HostEdge g) :=
  degreeGridFocus g (pathSeedRoot z.val a.1.val a.2.val x.val i)

theorem p3_physical_graph_edge_iff (hCanon : ∀ e∈g.toFinset,e.1<e.2) (a b : Fin N) :
    (degreePhysicalGraph N g).Adj a b ↔ edge a.val b.val∈g.toFinset := by
  change a≠b ∧ edge a.val b.val∈g.toFinset ↔ _
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    rintro rfl
    have he := hCanon _ h
    rw [edge_of_le le_rfl] at he
    exact (lt_irrefl _ he)

def p3_physical_seed_geometry (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (x z : Fin N) (hxz : x≠z) (a : Fin N×Fin N)
    (ha : a∈p3PhysicalSeedPool N g x z) :
    P3SeedReplayGeometry (os:=os) (L:=L) z x a (p3PhysicalFocus g x z a) := by
  let G := degreePhysicalGraph N g
  have ha' : a∈residualSimpleThreeSeedRoster G x z ∧ ¬G.Adj x a.1 ∧ ¬G.Adj z a.2 := mem_filter.mp ha
  have hEdge := p3_physical_graph_edge_iff (N:=N) hCanon
  let K : Finset ℕ := {z.val,x.val,a.1.val,a.2.val}
  have hK : (univ : Finset (Fin 4)).image (fun i=> (residualSeedQuad x z a i).val)=K := by
    ext y
    constructor
    · rintro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      fin_cases i <;> simp [residualSeedQuad,K]
    · intro h
      simp only [K,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl
      · exact mem_image.mpr ⟨0,mem_univ _,rfl⟩
      · exact mem_image.mpr ⟨3,mem_univ _,rfl⟩
      · exact mem_image.mpr ⟨1,mem_univ _,rfl⟩
      · exact mem_image.mpr ⟨2,mem_univ _,rfl⟩
  have hTri := (path_seed_actual_quad_initial g.toFinset hCanon G x z a Fin.val hEdge
    ha'.2.1 ha'.2.2).2
  rw [hK] at hTri
  have hR := path_seed_actual_roots_mem g.toFinset hCanon G x z a Fin.val hEdge ha'.1
  rw [hK] at hR
  let s := pathSeedPhysicalInduced g.toFinset K
  let root := pathSeedRoot z.val a.1.val a.2.val x.val
  let c := fun i=>rootCall (os:=os) (L:=L) i (p3PhysicalFocus g x z a i)
  have hp (i : Fin 3) : root i∈g.toFinset := (mem_filter.mp (hR i)).1
  obtain ⟨hxz',hxu,hxv,hzu,hzv,huv⟩ := residual_simple_seed_four_distinct G x z hxz a ha'.1
  have N₁ : x.val≠a.1.val := fun h=>hxu (Fin.ext h)
  have N₂ : z.val≠a.1.val := fun h=>hzu (Fin.ext h)
  have N₃ : z.val≠a.2.val := fun h=>hzv (Fin.ext h)
  have N₄ : a.1.val≠a.2.val := fun h=>huv (Fin.ext h)
  have N₅ : z.val≠x.val := fun h=>hxz' (Fin.ext h).symm
  have N₆ : a.2.val≠x.val := fun h=>hxv (Fin.ext h).symm
  have hinj : Function.Injective root := path_seed_roots_distinct _ _ _ _ N₁ N₂ N₃ N₄ N₅ N₆
  let owner : Edge→Call (Fin 3) g os L := fun e=>c (if e=root 0 then 0 else if e=root 1 then 1 else 2)
  have ho (i : Fin 3) : owner (root i)=c i := by
    fin_cases i <;> simp [owner,hinj.eq_iff]
  have hFocus (i : Fin 3) : (physicalCall (c i)).focus={root i} := degree_grid_focus_physical (hp i)
  have hn (i : Fin 3) : (physicalCall (c i)).parent=none := rfl
  refine ⟨s,owner,fun e he=>hCanon e (mem_filter.mp he).1,
    fun e he=>(mem_filter.mp he).1,fun e he=>(mem_filter.mp he).2,hTri,?_,?_,?_,?_,?_,?_,?_⟩
  · intro b hb d hd _ he
    refine mem_filter.mpr ⟨he,?_⟩
    rcases le_total b d with h|h
    · simpa only [edge_of_le h] using And.intro hb hd
    · simpa only [edge_comm b d,edge_of_le h] using And.intro hd hb
  · intro b hb
    have he (i : Fin 3) := hR i
    simp only [K,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl
    · exact ⟨root 0,he 0,by
        rcases le_total z.val a.1.val with h|h
        · left; exact congrArg Prod.fst (edge_of_le h).symm
        · right; rw [show root 0=edge a.1.val z.val from edge_comm _ _,edge_of_le h]⟩
    · exact ⟨root 2,he 2,by
        rcases le_total a.2.val x.val with h|h
        · right; rw [show root 2=edge a.2.val x.val from rfl,edge_of_le h]
        · left; rw [show root 2=edge x.val a.2.val from edge_comm _ _,edge_of_le h]⟩
    · exact ⟨root 0,he 0,by
        rcases le_total z.val a.1.val with h|h
        · right; rw [show root 0=edge z.val a.1.val from rfl,edge_of_le h]
        · left; rw [show root 0=edge a.1.val z.val from edge_comm _ _,edge_of_le h]⟩
    · exact ⟨root 2,he 2,by
        rcases le_total a.2.val x.val with h|h
        · left; rw [show root 2=edge a.2.val x.val from rfl,edge_of_le h]
        · right; rw [show root 2=edge x.val a.2.val from edge_comm _ _,edge_of_le h]⟩
  · intro i
    exact Or.inl ⟨hn i,by rw [hFocus i]; simp⟩
  · intro i e he
    change e∈(physicalCall (c i)).focus at he
    rw [hFocus i,mem_singleton] at he
    subst e
    exact ⟨hR i,ho i⟩
  · intro i e he
    change e∈(physicalCall (c i)).focus at he
    rw [hFocus i,mem_singleton] at he
    subst e
    have hOut (b d : ℕ) (hb : b∉({z.val,x.val}:Finset ℕ)) :
        ¬((edge b d).1∈({z.val,x.val}:Finset ℕ) ∧ (edge b d).2∈({z.val,x.val}:Finset ℕ)) := by
      rcases le_total b d with h|h
      · rw [edge_of_le h]
        exact fun hmem=>hb hmem.1
      · rw [edge_comm b d,edge_of_le h]
        exact fun hmem=>hb hmem.2
    have h₁ : a.1.val∉({z.val,x.val}:Finset ℕ) := by simp [Ne.symm N₂,Ne.symm N₁]
    have h₂ : a.2.val∉({z.val,x.val}:Finset ℕ) := by simp [Ne.symm N₃,N₆]
    fin_cases i
    · change ¬((edge z.val a.1.val).1∈_ ∧ (edge z.val a.1.val).2∈_)
      rw [edge_comm z.val a.1.val]
      exact hOut _ z.val h₁
    · exact hOut _ a.2.val h₁
    · exact hOut _ x.val h₂
  · exact ⟨hp 0,hp 1,by simpa only [show root 2=edge a.2.val x.val from rfl,edge_comm] using hp 2⟩
  · simp [List.nodup_cons,N₁,N₂,N₃,N₄,N₅,N₆,Ne.symm N₁,Ne.symm N₆]

theorem p3_physical_focus_eq (x z : Fin N) (a : Fin N×Fin N)
    (ha : a∈p3PhysicalSeedPool N g x z) (i : Fin 3) :
    physicalFocus (p3PhysicalFocus g x z a i)={pathSeedRoot z.val a.1.val a.2.val x.val i} := by
  have e := (residual_simple_seed_membership_edges _ x z a).mp (mem_filter.mp ha).1
  apply degree_grid_focus_physical
  fin_cases i
  · exact e.2.2.1.2
  · exact e.2.2.2.1.2
  · exact e.2.2.2.2.2

theorem p3_physical_focus_away (x z : Fin N) (a : Fin N×Fin N)
    (ha : a∈p3PhysicalSeedPool N g x z) (H : Finset ℕ)
    (hu : a.1.val∉H) (hv : a.2.val∉H) (i : Fin 3) :
    DegreeFocusAway (rootCall (os:=os) (L:=L) i (p3PhysicalFocus g x z a i)) H := by
  intro e he
  change e∈physicalFocus (p3PhysicalFocus g x z a i) at he
  rw [p3_physical_focus_eq x z a ha,mem_singleton] at he
  subst e
  have away (b d : ℕ) (hb : b∉H) : (edge b d).1∉H ∨ (edge b d).2∉H := by
    rcases le_total b d with h|h
    · rw [edge_of_le h]
      exact Or.inl hb
    · rw [edge_comm b d,edge_of_le h]
      exact Or.inr hb
  fin_cases i
  · change (edge z.val a.1.val).1∉H ∨ (edge z.val a.1.val).2∉H
    rw [edge_comm z.val a.1.val]
    exact away _ z.val hu
  · exact away _ a.2.val hu
  · exact away _ x.val hv

theorem p3_physical_plan_regular (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (x z : Fin N) (hxz : x≠z) (a : Fin N×Fin N) (ha : a∈p3PhysicalSeedPool N g x z)
    (fuel : ℕ) (hF : fuel≤L+1) :
    let cs := p3PlanCalls (os:=os) (L:=L) (p3PhysicalFocus g x z a)
    (∀ r∈cs,Regular (physicalCall r)) ∧
      (∀ r∈cs,fuel+r.history.back.length≤L+1) ∧
      cs.Pairwise (fun r s=>r.root≠s.root) ∧ cs.length≤3 := by
  dsimp only
  unfold p3PlanCalls
  refine ⟨?_,?_,?_,by simp⟩
  · intro r hr
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hr
    exact (p3_physical_seed_geometry (os:=os) (L:=L) hCanon x z hxz a ha).regular i
  · intro r hr
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hr
    simpa [rootCall] using hF
  · apply List.pairwise_ofFn.mpr
    intro i j hij
    exact ne_of_lt hij

theorem p3_physical_seed_history (x z : Fin N) (B : ℕ)
    (hB : ∀ u v : Fin N,u≠v →
      (hostHits (degreePhysicalGraph N g) u (neighbors (degreePhysicalGraph N g) v)).card≤B)
    (H : Finset ℕ) :
    ((p3PhysicalSeedPool N g x z).filter (fun q=>q.1.val∈H ∨ q.2.val∈H)).card≤
      2*B*H.card := by
  let U : Finset (Fin N) := univ.filter (fun v=>v.val∈H)
  have hU : U.card≤H.card := by
    have hi : U.image Fin.val⊆H := by
      intro y hy
      obtain ⟨v,hv,rfl⟩:=mem_image.mp hy
      exact (mem_filter.mp hv).2
    rw [←card_image_of_injective U Fin.val_injective]
    exact card_le_card hi
  have hs := residual_simple_seed_historical_labels (degreePhysicalGraph N g) x z B
    (fun u hu=>hB u x hu) (fun u hu=>hB u z hu) U
  have hN := (card_le_card (s:=(p3PhysicalSeedPool N g x z).filter (fun q=>q.1.val∈H ∨ q.2.val∈H))
    (t:=(residualSimpleThreeSeedRoster (degreePhysicalGraph N g) x z).filter
      (fun q=>q.1∈U ∨ q.2∈U)) (by
      intro q hq
      obtain ⟨hq',h⟩:=mem_filter.mp hq
      exact mem_filter.mpr ⟨(mem_filter.mp hq').1,by simpa [U] using h⟩))
  exact hN.trans (hs.trans (Nat.mul_le_mul_left _ hU))

theorem p3_physical_seed_pool_missing (x z : Fin N) (hxz : x≠z) (B : ℕ)
    (hB : ∀ u v : Fin N,u≠v →
      (hostHits (degreePhysicalGraph N g) u (neighbors (degreePhysicalGraph N g) v)).card≤B) :
    ((residualSimpleThreeSeedRoster (degreePhysicalGraph N g) x z) \
      p3PhysicalSeedPool N g x z).card≤2*B^2 := by
  have he : ((residualSimpleThreeSeedRoster (degreePhysicalGraph N g) x z) \
      p3PhysicalSeedPool N g x z) =
      (residualSimpleThreeSeedRoster (degreePhysicalGraph N g) x z).filter
        (fun q=> (degreePhysicalGraph N g).Adj x q.1 ∨ (degreePhysicalGraph N g).Adj z q.2) := by
    ext q
    simp only [p3PhysicalSeedPool,mem_sdiff,mem_filter]
    tauto
  rw [he]
  exact residual_simple_seed_extra_diagonal_count _ _ _ hxz B hB

end
end JSP960.TerminalDegreeAdaptive.ManySpines


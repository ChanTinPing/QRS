module

public import TrueFourCycleNativeTetraGreedyTape
public import TrueFourCycleNativeExteriorNamedSupport
public import TrueFourCycleNativeLateLongCoreHost
@[expose] public section

/-! Construct the six port-role certificate from the genuine induced
K4 around the disabled seed T. The three named faces are exactly the
faces containing the outside vertex; the fourth is not in the
physical suffix catalogue. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.AllPairPool
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {n : ℕ} {all : Finset Offer} {α : ℝ}

def tetraSeedVertex (T : Offer) : Fin 3→ℕ := ![T.a,T.b,T.c]

theorem tetra_seed_vertex_injective (T : Offer) :
    Function.Injective (tetraSeedVertex T) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [tetraSeedVertex,ne_of_lt T.ab,ne_of_lt T.bc,
    ne_of_lt (T.ab.trans T.bc),Ne.symm (ne_of_lt T.ab),Ne.symm (ne_of_lt T.bc),
    Ne.symm (ne_of_lt (T.ab.trans T.bc))]

theorem tetra_seed_vertices (T : Offer) :
    Finset.univ.image (tetraSeedVertex T)=faceVerts T := by
  ext z
  simp [Finset.mem_image,tetraSeedVertex,faceVerts,Fin.exists_fin_succ,or_left_comm,or_assoc,eq_comm]

def tetraLeft : Fin 3→Fin 3 := ![1,0,0]
def tetraRight : Fin 3→Fin 3 := ![2,2,1]

theorem tetra_named_base_pair (i : Fin 3) : ({tetraLeft i,tetraRight i}:Finset (Fin 3))=
    Finset.univ.erase i := by fin_cases i <;> decide

def tetraRoleEdge (T : Offer) (z : ℕ) : TetraPortKey→Edge
  | .inl i => edge (tetraSeedVertex T (tetraLeft i)) (tetraSeedVertex T (tetraRight i))
  | .inr j => edge z (tetraSeedVertex T j)

theorem tetra_role_edges_injective (T : Offer) (z : ℕ) (hz : z∉faceVerts T) :
    Function.Injective (tetraRoleEdge T z) := by
  have hAway (i : Fin 3) : z≠tetraSeedVertex T i := by
    intro h
    exact hz (tetra_seed_vertices T ▸ Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h.symm⟩)
  have hB := tetra_seed_vertex_injective T
  rintro (i|i) (j|j) h
  · have hE := edge_eq_iff.mp h
    rcases hE with ⟨hL,hR⟩|⟨hL,hR⟩
    · have hh : tetraLeft i=tetraLeft j := hB hL
      have hk : tetraRight i=tetraRight j := hB hR
      fin_cases i <;> fin_cases j <;> simp_all [tetraLeft,tetraRight]
    · have hh : tetraLeft i=tetraRight j := hB hL
      have hk : tetraRight i=tetraLeft j := hB hR
      fin_cases i <;> fin_cases j <;> simp_all [tetraLeft,tetraRight]
  · rcases edge_eq_iff.mp h with ⟨hA,_⟩|⟨_,hA⟩
    · exact (hAway _ hA.symm).elim
    · exact (hAway _ hA.symm).elim
  · rcases edge_eq_iff.mp h with ⟨hA,_⟩|⟨hA,_⟩ <;> exact (hAway _ hA).elim
  · rcases edge_eq_iff.mp h with ⟨_,hA⟩|⟨hA,_⟩
    · exact congrArg Sum.inr (hB hA)
    · exact (hAway _ hA).elim

def tetraEnabledFaceVerts (T : Offer) (z : ℕ) (i : Fin 3) : Finset ℕ :=
  {z,tetraSeedVertex T (tetraLeft i),tetraSeedVertex T (tetraRight i)}

theorem tetra_enabled_face_verts_exact (T : Offer) (z : ℕ) (i : Fin 3) :
    tetraEnabledFaceVerts T z i=insert z ((Finset.univ.erase i).image (tetraSeedVertex T)) := by
  rw [←tetra_named_base_pair]
  simp [tetraEnabledFaceVerts]

theorem tetra_disabled_face_roster_covers (T U : Offer) (z : ℕ)
    (hz : z∉faceVerts T) (hUV : faceVerts U⊆insert z (faceVerts T)) (hUT : U≠T) :
    ∃ i,faceVerts U=tetraEnabledFaceVerts T z i := by
  classical
  have hm : ∃ i,tetraSeedVertex T i∉faceVerts U := by
    by_contra! h
    have hSub : faceVerts T⊆faceVerts U := by
      rw [←tetra_seed_vertices]
      rintro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact h i
    have hCard : (faceVerts U).card ≤ (faceVerts T).card := by rw [faceVerts_card,faceVerts_card]
    exact hUT (offer_eq_of_verts_eq (Finset.eq_of_subset_of_card_le hSub hCard).symm)
  obtain ⟨i,hi⟩ := hm
  refine ⟨i,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro e he
    rw [tetra_enabled_face_verts_exact]
    rcases Finset.mem_insert.mp (hUV he) with rfl|heT
    · exact Finset.mem_insert_self _ _
    · rw [←tetra_seed_vertices] at heT
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp heT
      have hj : j≠i := fun hj=>hi (hj ▸ he)
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,by simp [hj],rfl⟩)
  · rw [faceVerts_card]
    unfold tetraEnabledFaceVerts
    have hPair : tetraLeft i≠tetraRight i := by fin_cases i <;> decide
    have hAway (j : Fin 3) : z≠tetraSeedVertex T j := fun h=>
      hz (tetra_seed_vertices T ▸ Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h.symm⟩)
    simp [hAway, (tetra_seed_vertex_injective T).ne hPair]

set_option maxHeartbeats 19000000 in
def make_native_disabled_tetra_roles
    (G : NativeTerminalEndpoint n α all g) (T : Offer) (z : ℕ) (hz : z∉faceVerts T)
    (hLive : tetraNamedSeed (insert z (faceVerts T))⊆g.toFinset) :
    NativeDisabledTetraRoles g (seedDisabledCatalog all g T)
      (tetraNamedBan (tetraNamedSeed (insert z (faceVerts T))) (seedDisabledCatalog all g T)) := by
  classical
  let os := seedDisabledCatalog all g T
  let V := insert z (faceVerts T)
  let S := tetraNamedSeed V
  let ban := tetraNamedBan S os
  have hT (j : Fin 3) : tetraSeedVertex T j∈faceVerts T :=
    tetra_seed_vertices T ▸ Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hzAway (j : Fin 3) : z≠tetraSeedVertex T j := fun h=>hz (h.symm ▸ hT j)
  have hPair (j : Fin 3) : tetraSeedVertex T (tetraLeft j)≠tetraSeedVertex T (tetraRight j) :=
    (tetra_seed_vertex_injective T).ne (by fin_cases j <;> decide)
  have hEdge (a b : ℕ) (ha : a∈V) (hb : b∈V) (hn : a≠b) : edge a b∈S := by
    unfold edge
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right h]
      exact mem_tetraNamedSeed.mpr ⟨ha,hb,lt_of_le_of_ne h hn⟩
    · rw [min_eq_right h,max_eq_left h]
      exact mem_tetraNamedSeed.mpr ⟨hb,ha,lt_of_le_of_ne h hn.symm⟩
  have hRole (j : TetraPortKey) : tetraRoleEdge T z j∈S := by
    rcases j with i|i
    · exact hEdge _ _ (Finset.mem_insert_of_mem (hT _)) (Finset.mem_insert_of_mem (hT _)) (hPair i)
    · exact hEdge _ _ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (hT _)) (hzAway _)
  let ports : TetraPortKey↪HostEdge g := ⟨fun i=>⟨_,hLive (hRole i)⟩,
    fun _ _ h=>tetra_role_edges_injective T z hz (congrArg Subtype.val h)⟩
  have hExist (i : Fin 3) : ∃ U : OfferType os,faceVerts U.val=tetraEnabledFaceVerts T z i := by
    obtain ⟨U,hu⟩ := offer_exists_on_three z (tetraSeedVertex T (tetraLeft i))
      (tetraSeedVertex T (tetraRight i)) (hzAway _) (hzAway _).symm (hPair i).symm
    have hEU : faceEdges U={tetraRoleEdge T z (.inl i),
      tetraRoleEdge T z (.inr (tetraLeft i)),tetraRoleEdge T z (.inr (tetraRight i))} := by
      have hShape := faceEdges_eq_of_three (t:=U)
        (show z∈faceVerts U by rw [hu]; simp)
        (show tetraSeedVertex T (tetraLeft i)∈faceVerts U by rw [hu]; simp)
        (show tetraSeedVertex T (tetraRight i)∈faceVerts U by rw [hu]; simp)
        (hzAway _) (hzAway _) (hPair i)
      rw [hShape]
      ext e
      simp [tetraRoleEdge,or_comm,or_left_comm,or_assoc]
    have hOK : Eligible g U := by
      rw [eligible_iff_edges]
      intro e he
      have he' := mem_faceEdges.mpr he
      rw [hEU] at he'
      rcases Finset.mem_insert.mp he' with rfl|he'
      · exact List.mem_toFinset.mp (hLive (hRole _))
      · rcases Finset.mem_insert.mp he' with rfl|he'
        · exact List.mem_toFinset.mp (hLive (hRole _))
        · rcases Finset.mem_singleton.mp he' with rfl
          exact List.mem_toFinset.mp (hLive (hRole _))
    have hn : U≠T := fun h=>hz (h ▸ (show z∈faceVerts U by rw [hu]; simp))
    refine ⟨⟨U,List.mem_toFinset.mpr ((mem_trim_iff _ _ _).mpr ?_)⟩,hu⟩
    exact ⟨List.mem_toFinset.mp (G.full_pool U hOK),by simpa using hn⟩
  let τ (i : Fin 3) : OfferType os := (hExist i).choose
  have hτ (i : Fin 3) : faceVerts (τ i).val=tetraEnabledFaceVerts T z i := (hExist i).choose_spec
  have hτInj : Function.Injective τ := by
    intro i j hij
    by_cases hn : i = j
    · exact hn
    · exfalso
      have hFi : tetraSeedVertex T i∉tetraEnabledFaceVerts T z i := by
        rw [tetra_enabled_face_verts_exact]
        simp [Ne.symm (hzAway i),(tetra_seed_vertex_injective T).eq_iff]
      have hFj : tetraSeedVertex T i∈tetraEnabledFaceVerts T z j := by
        rw [tetra_enabled_face_verts_exact]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,by simp [hn],rfl⟩)
      have hEq : tetraEnabledFaceVerts T z i = tetraEnabledFaceVerts T z j := by
        rw [←hτ i,←hτ j,hij]
      exact hFi (hEq.symm ▸ hFj)
  refine ⟨⟨τ,hτInj⟩,ports,?_,?_⟩
  · intro U hU
    rw [mem_tetraNamedBan hU]
    constructor
    · intro h
      have hu := face_edges_in_tetra_seed_imply_vertices_subset h
      have hn : U≠T := by simpa using ((mem_trim_iff _ _ _).mp hU).2
      obtain ⟨i,hi⟩ := tetra_disabled_face_roster_covers T U z hz hu hn
      exact ⟨i,offer_eq_of_verts_eq ((hτ i).trans hi.symm)⟩
    · rintro ⟨i,rfl⟩ e he
      have hv := face_edge_endpoints he
      have hS : faceVerts (τ i).val⊆V := by
        rw [hτ i,tetra_enabled_face_verts_exact]
        change insert z ((Finset.univ.erase i).image (tetraSeedVertex T)) ⊆ insert z (faceVerts T)
        rw [←tetra_seed_vertices T]
        exact Finset.insert_subset_insert z (Finset.image_subset_image (Finset.erase_subset i (Finset.univ : Finset (Fin 3))))
      have hl : e.1<e.2 := G.canonical _ ((eligible_iff_edges.mp (seed_disabled_catalog_eligible all g T _ hU))
        _ (mem_faceEdges.mp he))
      exact mem_tetraNamedSeed.mpr ⟨hS hv.1,hS hv.2,hl⟩
  · intro i
    have hShape := faceEdges_eq_of_three (t:=(τ i).val)
      (show z∈faceVerts (τ i).val by rw [hτ]; simp [tetraEnabledFaceVerts])
      (show tetraSeedVertex T (tetraLeft i)∈faceVerts (τ i).val by rw [hτ]; simp [tetraEnabledFaceVerts])
      (show tetraSeedVertex T (tetraRight i)∈faceVerts (τ i).val by rw [hτ]; simp [tetraEnabledFaceVerts])
      (hzAway _) (hzAway _) (hPair i)
    ext e
    rw [namedGateResources_mem]
    change e.val ∈ faceEdges (τ i).val ↔ _
    rw [hShape]
    simp only [tetraGreedyResources,←tetra_named_base_pair,Finset.map_insert,Finset.map_singleton,
      Finset.mem_insert,Finset.mem_singleton,Function.Embedding.inr]
    simp [ports,tetraRoleEdge,Subtype.ext_iff,or_comm,or_left_comm,or_assoc]

end
end JSP960.TrueFourCycle

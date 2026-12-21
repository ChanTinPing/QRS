module

public import BookSingleSurvivalPrefixExpectation
@[expose] public section

/-! # Marked risk depends only on its two physical tips -/
namespace JSP960.BookSingleSurvival.MarkedInvariance
open JSP960.RemovalProcess JSP960.TerminalInvariants
open SeedAndAncestors MarkedCover MarkedReplay OffPathEnvelope WitnessMass
open scoped BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def labelEnum (U : Finset ℕ) (m : ℕ) (h : U.card = m) : Fin m → ℕ := fun i =>
  ((Fintype.equivFin {x // x ∈ U}).symm
    (Fin.cast (by rw [Fintype.card_coe,h]) i)).1

def physicalRisk (n d B m : ℕ) (D : ℝ) (H : Graph)
    (phy : Fin 4 → Finset Edge) (seed : Finset Edge)
    (U : Finset ℕ) (h : U.card = m) : ℝ :=
  2 * (((scale D)^3/((3:ℝ)/4)^2) * coeff (4*(B:ℝ)*timeBudget D) d) +
    (if PairScore.seedExtra H seed U then 1 else 0) +
     ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ code : CodeEvent.Code n m a.1 b.1 c.1,
       if PairScore.isLive code phy seed (labelEnum U m h) H then PairScore.clockCoef D a.1 b.1 c.1 else 0

theorem physicalRisk_congr (n d B m m' : ℕ) (D : ℝ) (H : Graph)
    (phy phy' : Fin 4 → Finset Edge) (seed seed' : Finset Edge)
    (U U' : Finset ℕ) (h : U.card = m) (h' : U'.card = m')
    (hs : seed = seed') (hp : phy = phy') (hu : U = U') :
    physicalRisk n d B m D H phy seed U h = physicalRisk n d B m' D H phy' seed' U' h' := by
  subst seed'; subst phy'; subst U'; subst m; subst m'
  rfl

theorem seed_congr {J J' : Type*} [DecidableEq J] [DecidableEq J']
    (u v : ℕ) (tip : J → ℕ) (tip' : J' → ℕ)
    (r s : Tags J) (r' s' : Tags J')
    (hr : tip r.2 = tip' r'.2) (hs : tip s.2 = tip' s'.2) :
    markedSeed u v tip ({r.2,s.2} : Finset J) =
    markedSeed u v tip' ({r'.2,s'.2} : Finset J') := by
  ext e
  simp only [markedSeed, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x,hx,he⟩
    rcases hx with rfl|rfl
    · exact ⟨r'.2,Or.inl rfl,hr ▸ he⟩
    · exact ⟨s'.2,Or.inr rfl,hs ▸ he⟩
  · rintro ⟨x,hx,he⟩
    rcases hx with rfl|rfl
    · exact ⟨r.2,Or.inl rfl,hr.symm ▸ he⟩
    · exact ⟨s.2,Or.inr rfl,hs.symm ▸ he⟩

theorem vertex_congr {J J' : Type*} [DecidableEq J] [DecidableEq J']
    (u v : ℕ) (tip : J → ℕ) (tip' : J' → ℕ)
    (r s : Tags J) (r' s' : Tags J')
    (hr : tip r.2 = tip' r'.2) (hs : tip s.2 = tip' s'.2) :
    markedVerts u v tip ({r.2,s.2} : Finset J) =
    markedVerts u v tip' ({r'.2,s'.2} : Finset J') := by
  simp only [markedVerts,Finset.image_insert,Finset.image_singleton,hr,hs]

theorem two_tips_determine_marked_risk {J J' : Type*} [DecidableEq J] [DecidableEq J']
    (u v : ℕ) (huv : u ≠ v)
    (tip : J → ℕ) (tip' : J' → ℕ)
    (inj : Function.Injective tip) (inj' : Function.Injective tip')
    (away : ∀ x, tip x ≠ u ∧ tip x ≠ v) (away' : ∀ x, tip' x ≠ u ∧ tip' x ≠ v)
    (r s : Tags J) (r' s' : Tags J')
    (hr : tip r.2 = tip' r'.2) (hs : tip s.2 = tip' s'.2)
    (H : Graph) (d n B : ℕ) (D : ℝ) :
    PairScore.markedRisk u v huv tip inj away r s H d n B D =
    PairScore.markedRisk u v huv tip' inj' away' r' s' H d n B D := by
  classical
  let M : Finset J := {r.2,s.2}
  let M' : Finset J' := {r'.2,s'.2}
  let pr (a : Fin 4) : Finset Edge := {watchedEdge u v tip (indexedRoots r s a)}
  let pr' (a : Fin 4) : Finset Edge := {watchedEdge u v tip' (indexedRoots r' s' a)}
  have pp : pr = pr' := by
    funext i
    unfold pr pr' watchedEdge indexedRoots
    by_cases hi : i.val < 2 <;> simp only [hi,ite_true,ite_false,hr,hs]
  change physicalRisk n d B (M.card+2) D H pr (markedSeed u v tip M)
    (markedVerts u v tip M) (marked_verts_card u v huv tip inj away M) =
    physicalRisk n d B (M'.card+2) D H pr' (markedSeed u v tip' M')
    (markedVerts u v tip' M') (marked_verts_card u v huv tip' inj' away' M')
  exact physicalRisk_congr n d B _ _ D H pr pr' _ _ _ _ _ _
    (seed_congr u v tip tip' r s r' s' hr hs) pp (vertex_congr u v tip tip' r s r' s' hr hs)

end
end JSP960.BookSingleSurvival.MarkedInvariance


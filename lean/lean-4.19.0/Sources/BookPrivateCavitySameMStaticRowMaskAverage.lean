module

public import BookPrivateCavitySameMStaticRowMaskWitness
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {G V : Type*} [Fintype G] [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1600000 in
theorem row_susceptibility_mask_average
    (A : G → V → V → Bool) (X : G → RowState V)
    (hSym : ∀ g x y,A g x y=A g y x) (hLoop : ∀ g x,A g x x=false)
    (s K d parity : ℕ) (uv : G → Bool)
    (hNo : ∀ g x w,IsHostWalkFrom (rowXorNeighbors (A g) (X g)) (K+1) x w → ¬w.Nodup)
    (weight : G → ℝ) (hW : ∀ g,0≤weight g)
    (q ε : ℝ) (hq : 0≤q) (hq' : q≤1) (hSmall : ((2*s*K:ℕ):ℝ)*q+ε≤1/2)
    (good : G → (Sym2 V → Bool) → Bool)
    (hGood : ∀ g,weightedTest (maskWeight q) (fun b=> !(good g b))≤ε)
    (hCap : ∀ g b,good g b=true → 
      X g∈cappedRowStates (fullExposedEdges (A g) (hSym g) b) (uv g) d parity) :
    (∑ g,weight g*
      (restrictedComponentSquareMass (rowExclusiveSupport (X g)) (rowXorComp (A g) (X g) (hSym g) (hLoop g)))^s) ≤
      2*(∑ g,weight g*(∑ b : Sym2 V → Bool,maskWeight q b*
        (if good g b then ((frozenMarkedCover (fullExposedEdges (A g) (hSym g) b)
          s (2*s*K) (uv g) d parity (X g)).card:ℝ) else 0))) := by
  classical
  let orig (g : G) := rowMarkedTupleRoster (A g) (X g) (hSym g) (hLoop g) s
  let cover (g : G) (b : Sym2 V → Bool) :=
    if good g b then frozenMarkedCover (fullExposedEdges (A g) (hSym g) b)
      s (2*s*K) (uv g) d parity (X g) else ∅
  have hWitness (g : G) (t : Fin s → V×V) (hT : t∈orig g) := actual_row_marked_mask_witness
    (A g) (X g) (hSym g) (hLoop g) s K (hNo g) t hT (uv g) d parity
  let edges (g : G) (t : Fin s → V×V) :=
    if h : t∈orig g then Classical.choose (hWitness g t h) else ∅
  have hSpec (g : G) (t : Fin s → V×V) (hT : t∈orig g) :
      (edges g t).card≤2*s*K ∧
      ∀ b, (∀ e∈edges g t,b e=false) → good g b=true → t∈cover g b := by
    rw [show edges g t=Classical.choose (hWitness g t hT) by simp [edges,hT]]
    obtain ⟨hc,h⟩ := Classical.choose_spec (hWitness g t hT)
    exact ⟨hc,fun b he hG=>by simpa [cover,hG] using h b he (hCap g b hG)⟩
  have h := retained_roster_card_expectation weight hW orig cover good q ε hq hq' hGood edges
    (fun g t ht=> (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (hSpec g t ht).1) hq) _).trans hSmall)
    (fun g t ht b hG he=>(hSpec g t ht).2 b he hG)
  simp_rw [orig,rowMarkedTupleRoster_card] at h
  apply h.trans_eq
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  unfold cover
  cases h : good g b <;> simp [h]

end JSP960.BookPrivateCavity.SameM

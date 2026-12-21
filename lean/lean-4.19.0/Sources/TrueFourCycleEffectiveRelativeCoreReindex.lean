module

public import TrueFourCycleEffectiveRelativeCorePairedField
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset MeasureTheory JSP960.BookPrivateCavity
open scoped Classical BigOperators Interval Topology
noncomputable section
variable {E T U : Type*} [DecidableEq T] [DecidableEq U]

theorem effective_core_reindex_omitted_product
    (C : Catalog (E:=E) (T:=T)) (D : Catalog (E:=E) (T:=U)) (f : U ↪ T)
    (hRows : ∀ e,(D.offers e).map f=C.offers e)
    (J : E→T→ℝ→ℝ) (K : E→U→ℝ→ℝ) (hK : ∀ e a t,K e a t=J e (f a) t)
    (e : E) (a : U) (t : ℝ) :
    D.omit K e a t=C.omit J e (f a) t := by
  unfold Catalog.omit
  have hE : ((D.offers e).erase a).map f=(C.offers e).erase (f a) := by
    rw [←hRows]
    exact (Finset.map_erase f (D.offers e) a)
  rw [←hE,Finset.prod_map]
  simp only [hK]

theorem effective_core_reindex_depth_hit
    (C : Catalog (E:=E) (T:=T)) (D : Catalog (E:=E) (T:=U)) (f : U ↪ T)
    (hRows : ∀ e,(D.offers e).map f=C.offers e)
    (hL : ∀ e a,D.left e a=C.left e (f a))
    (hR : ∀ e a,D.right e a=C.right e (f a)) :
    ∀ n e a t,D.depthHit n e a t=C.depthHit n e (f a) t := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro e a t
    simp only [Catalog.depthHit,hL,hR,
      effective_core_reindex_omitted_product C D f hRows _ _ ih]

omit [DecidableEq T] [DecidableEq U] in
theorem effective_core_reindex_survival
    (C : Catalog (E:=E) (T:=T)) (D : Catalog (E:=E) (T:=U)) (f : U ↪ T)
    (hRows : ∀ e,(D.offers e).map f=C.offers e)
    (J : E→T→ℝ→ℝ) (K : E→U→ℝ→ℝ) (hK : ∀ e a t,K e a t=J e (f a) t)
    (e : E) (t : ℝ) :
    D.survive K e t=C.survive J e t := by
  unfold Catalog.survive
  rw [←hRows,Finset.prod_map]
  simp only [hK]

#print axioms effective_core_reindex_depth_hit
end
end JSP960.TrueFourCycle

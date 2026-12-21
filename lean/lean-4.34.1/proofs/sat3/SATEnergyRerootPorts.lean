module

public import SATEnergyRerootPhysicalChild
@[expose] public section

/-!
# Exact typed port correspondence under one physical address prefix

Non-root queries omit the corresponding actual parent on both sides.
All owners supporting them are in bijection with the scoped owners
below the named physical child, including selection within the round.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

def prefixRootClause (a : HalfAddress) : PhysicalRootClause → PhysicalRootClause :=
  Option.map (fun x => ((x.1.1,a::x.1.2),x.2.1,x.2.2))

def prefixRootPort (a : HalfAddress) (e : ActualRootPort) : ActualRootPort :=
  (prefixRootClause a e.1,e.2)

theorem prefixRootClause_injective (a : HalfAddress) : Function.Injective (prefixRootClause a) := by
  intro c d h
  cases c <;> cases d
  · rfl
  · simp [prefixRootClause] at h
  · simp [prefixRootClause] at h
  · rename_i x y
    rcases x with ⟨⟨i,l⟩,s,n⟩
    rcases y with ⟨⟨j,k⟩,t,m⟩
    simpa [prefixRootClause] using h

theorem prefixNamedPort (a : HalfAddress) (v : PhysicalRootVariable) (s : Bool) (n : ℕ) (j : Fin 3) :
    namedRootPort (prefixRootClause a (some (v,s,n))) j =
      (((namedRootPort (some (v,s,n)) j).1.1,a::(namedRootPort (some (v,s,n)) j).1.2),
        (namedRootPort (some (v,s,n)) j).2) := by
  by_cases h : j.val=0 <;> simp only [prefixRootClause,Option.map_some,namedRootPort,h,ite_true,ite_false,
    List.cons_append]

theorem prefixUpward (a : HalfAddress) (i : Fin 3) {e : ActualRootPort}
    (h : isUpwardPort i e) : isScopedUpward i (InNamedBranch a) (prefixRootPort a e) := by
  obtain ⟨v,s,n,he,hv,h0⟩ := h
  constructor
  · exact ⟨(v.1,a::v.2),s,n,by simp [prefixRootPort,prefixRootClause,he],hv,h0⟩
  · unfold prefixRootPort
    rw [he,prefixNamedPort]
    exact ⟨_,rfl⟩

theorem prefixUpward_surj (a : HalfAddress) (i : Fin 3) {e : ActualRootPort}
    (h : isScopedUpward i (InNamedBranch a) e) :
    ∃ f,isUpwardPort i f ∧ prefixRootPort a f=e := by
  obtain ⟨⟨v,s,n,hc,hv,h0⟩,hU⟩ := h
  have hzero : e.2=0 := Fin.ext h0
  rw [hc,hzero] at hU
  change InNamedBranch a v.2 at hU
  obtain ⟨l,hl⟩ := hU
  refine ⟨(some ((i,l),s,n),0),⟨(i,l),s,n,rfl,rfl,rfl⟩,?_⟩
  rcases v with ⟨j,k⟩
  change j=i at hv
  change k=a::l at hl
  exact Prod.ext (by simp [prefixRootPort,prefixRootClause,hc,hv,hl]) hzero.symm

theorem prefixMakesValue (a : HalfAddress) (v u : PhysicalRootVariable) (s t : Bool) (n m : ℕ)
    (j k : Fin 3) (b : Bool) :
    makesValue (some (v,s,n),j) (some (u,t,m),k) b ↔
      makesValue (prefixRootPort a (some (v,s,n),j)) (prefixRootPort a (some (u,t,m),k)) b := by
  unfold makesValue prefixRootPort
  rw [prefixNamedPort,prefixNamedPort]
  simp only [Prod.mk.injEq,List.cons.injEq,true_and]
  have he : prefixRootClause a (some (v,s,n)) = prefixRootClause a (some (u,t,m)) ↔
      (some (v,s,n) : PhysicalRootClause) = some (u,t,m) :=
    (prefixRootClause_injective a).eq_iff
  simp only [ne_eq,he,← Prod.ext_iff]

def shiftedUpHistory (a : HalfAddress) (i : Fin 3) (small large : ActualHistory) : Prop :=
  ∀ e,isUpwardPort i e → ∀ r,small e r = large (prefixRootPort a e) r

theorem rerootCavity_internal (w : RootClockWorld) (i : Fin 3) (a : HalfAddress)
    (l : TapeAddress) (s : Bool) (n : ℕ) (j : Fin 3) (hj : j.val ≠ 0)
    {p q : ActualHistory} (h : shiftedUpHistory a i p q) :
    trueCavityReq (rerootChildWorld w i a) p (some ((i,l),s,n)) j =
      trueCavityReq w q (some ((i,a::l),s,n)) j := by
  let c : PhysicalRootClause := some ((i,l),s,n)
  let cl : PhysicalRootClause := prefixRootClause a c
  have hprefix := prefixNamedPort a (i,l) s n j
  have hi : (namedRootPort c j).1.1=i := namedRootPort_same_half _ _ _ _
  have hb : (namedRootPort cl j).1.1=i := by rw [hprefix]; exact hi
  have hp : namedParentClause (namedRootPort c j).1 = c :=
    namedRootPort_parent_of_child _ _ _ _ hj
  have hq : namedParentClause (namedRootPort cl j).1 = cl :=
    namedRootPort_parent_of_child (i,a::l) s n j hj
  funext r b
  change trueCavityReq (rerootChildWorld w i a) p c j r b = trueCavityReq w q cl j r b
  have ht : trueProposal (rerootChildWorld w i a) (namedRootPort c j).1 r
      (frameBit (namedRootPort c j).2 b) =
      trueProposal w (namedRootPort cl j).1 r (frameBit (namedRootPort cl j).2 b) := by
    unfold trueProposal
    rw [hprefix]
    have hvar : (namedRootPort c j).1 = (i,(namedRootPort c j).1.2) := Prod.ext hi rfl
    conv_lhs => rw [hvar,rerootChild_rows]
    simp only [c] at hi ⊢
    rw [hi]
  unfold trueCavityReq
  rw [ht]
  congr 1
  apply propext
  constructor
  · rintro ⟨e,he,hr⟩
    have heup : isUpwardPort i e := hi ▸ makesValue_from_up e (c,j) b hp he
    have kep := heup
    obtain ⟨v,t,m,hc,_,_⟩ := kep
    refine ⟨prefixRootPort a e,?_,h e heup r ▸ hr⟩
    rcases e with ⟨ec,k⟩
    change ec = some (v,t,m) at hc
    subst ec
    exact (prefixMakesValue a v (i,l) t s m n k j b).mp he
  · rintro ⟨e,he,hr⟩
    have heup : isUpwardPort i e := hb ▸ makesValue_from_up e (cl,j) b hq he
    have hscope : isScopedUpward i (InNamedBranch a) e := by
      refine ⟨heup,?_⟩
      rw [he.2.1,hprefix]
      exact ⟨_,rfl⟩
    obtain ⟨f,hf,rfl⟩ := prefixUpward_surj a i hscope
    have kep := hf
    obtain ⟨v,t,m,hc,_,_⟩ := kep
    refine ⟨f,?_,(h f hf r).symm ▸ hr⟩
    rcases f with ⟨fc,k⟩
    change fc = some (v,t,m) at hc
    subst fc
    exact (prefixMakesValue a v (i,l) t s m n k j b).mpr he

#print axioms prefixUpward_surj
#print axioms prefixMakesValue
#print axioms rerootCavity_internal
end Response.SATModel.EnergyBridge

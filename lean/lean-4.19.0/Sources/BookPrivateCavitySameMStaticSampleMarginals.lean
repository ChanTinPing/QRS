module

public import BookPrivateCavitySameMStaticSampleRootPairs
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {I V : Type*} [Fintype V] [DecidableEq V]

def sampledRootPair (w : (I×Bool)↪V) (e : Equiv.Perm V) (i : I) : Bool↪V :=
  permImageEmbedding e (⟨fun b=>w (i,b),fun _ _ he=>congrArg Prod.snd (w.injective he)⟩)

def rootSampleQuad (w : (I×Bool)↪V) (i j : I) (hij : i≠j) : (Bool×Bool)↪V :=
  ⟨fun b=>w ((if b.1 then j else i),b.2),by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    have hp := w.injective he
    have hf := congrArg Prod.fst hp
    have hs := congrArg Prod.snd hp
    cases a <;> cases c
    · exact congrArg (fun x=>(false,x)) hs
    · exact (hij hf).elim
    · exact (hij hf.symm).elim
    · exact congrArg (fun x=>(true,x)) hs⟩

theorem sampledRootPair_single_marginal (w : (I×Bool)↪V) (i : I) (f : (Bool↪V)→ℝ) :
    (∑ e : Equiv.Perm V,f (sampledRootPair w e i))/(Fintype.card (Equiv.Perm V):ℝ)=
      (∑ p : Bool↪V,f p)/(Fintype.card (Bool↪V):ℝ) :=
  uniform_perm_embedding_marginal _ f

theorem sampledRootPair_double_marginal (w : (I×Bool)↪V) (i j : I) (hij : i≠j)
    (f : (Bool↪V)→(Bool↪V)→ℝ) :
    (∑ e : Equiv.Perm V,f (sampledRootPair w e i) (sampledRootPair w e j))/
      (Fintype.card (Equiv.Perm V):ℝ)=
      (∑ q : (Bool×Bool)↪V,f (splitRootEmbedding q false) (splitRootEmbedding q true))/
        (Fintype.card ((Bool×Bool)↪V):ℝ) := by
  let g := fun q : (Bool×Bool)↪V=>f (splitRootEmbedding q false) (splitRootEmbedding q true)
  have h := uniform_perm_embedding_marginal (rootSampleQuad w i j hij) g
  exact h

end JSP960.BookPrivateCavity.SameM

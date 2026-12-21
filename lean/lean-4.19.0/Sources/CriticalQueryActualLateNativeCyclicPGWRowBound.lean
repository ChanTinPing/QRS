module

public import CriticalQueryActualLateNativeCyclicPGWAtomLaw
public import CriticalQueryActualLateNativeCyclicPGWReplayEncoding
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference Poissonization
open scoped Classical
noncomputable section

abbrev NativePgwQualifiedTape {r W T L : ℕ} (u : Fin L→Option (Fin r))
    (C : NativeLabelledCycleBlock r) :=
  {z : Path (Option (Fin (W+3))) T×(Fin C.1.card↪Fin r)//
    nativePgwQualifiedPlacement u C z.1 z.2}

set_option maxHeartbeats 5100000 in
theorem native_pgw_canonical_row_of_replay_data {r W T L : ℕ}
    (μ : ℝ) (hμ : 0≤μ) (u : Fin L→Option (Fin r))
    (hSeed : nativeCyclicCanonicalSeedLegal u T) (C : NativeLabelledCycleBlock r)
    [Fintype (Fin C.1.card↪Fin r)] [Nonempty (Fin C.1.card↪Fin r)]
    (B : Fin r→Finset (Fin r)) (O : Type*) [Fintype O]
    (D : NativePgwQualifiedTape (W:=W) (T:=T) u C→NativePgwReplayData C.1 B)
    (code : NativePgwQualifiedTape (W:=W) (T:=T) u C→O)
    (hSeedLen : ∀ z,(D z).roots.length=(nativeCyclicCanonicalSeedList u).sum)
    (hRows : ∀ z,nativePgwFifoCountList (D z).rows=nativePgwLiteralSizes W T z.val.1)
    (hOrder : ∀ a b,code a=code b→(D a).roots=(D b).roots)
    (hComplete : ∀ a b,(D a).roots=(D b).roots→(D a).rows=(D b).rows→a=b) :
    (nativeCyclicCanonicalPgwKernel r W T L μ hμ u).mass (some C) ≤
      (Fintype.card O:ℝ)*((Real.exp (-μ))^C.1.card*
        μ^(C.1.card-(nativeCyclicCanonicalSeedList u).sum)/(r.descFactorial C.1.card:ℝ)) := by
  let A := Path (Option (Fin (W+3))) T×(Fin C.1.card↪Fin r)
  let F : A→Prop := fun z=>nativePgwQualifiedPlacement u C z.1 z.2
  let P := pathLaw (forestPlantedVisibleKernel (nativeCyclicCanonicalSeedList u).sum W μ hμ) [] T
  let Q := uniformFinite (Fin C.1.card↪Fin r)
  let τ := join P (fun _=>Q)
  have hLaw :
      (nativeCyclicCanonicalPgwKernel r W T L μ hμ u).mass (some C)=eventProb τ F :=
    native_pgw_canonical_atom_labelled_path μ hμ u hSeed C
  rw [hLaw]
  refine native_pgw_labelled_atom_from_fibre (O:=O) C.1 (fun x=>(B x).card) τ F r
    (nativeCyclicCanonicalSeedList u).sum μ hμ (by simpa using card_le_univ C.1)
    (nativePgwReplayCode D code hOrder hComplete) ?_
  intro z hz
  let y : NativePgwQualifiedTape (W:=W) (T:=T) u C := ⟨z,hz⟩
  have hGood : nativePgwLiteralTapeGood (nativeCyclicCanonicalSeedList u).sum W [] T z.1 := hz.1.1
  have h := native_pgw_literal_tape_mass _ W T μ hμ [] z.1 hGood
  dsimp only at h
  change P.mass z.1= _ at h
  have hLen : (nativePgwLiteralSizes W T z.1).length=C.1.card := by
    rw [←hRows y,nativePgwFifoCountList,List.length_map,(D y).row_count]
  have hSum : (nativePgwLiteralSizes W T z.1).sum=C.1.card-(nativeCyclicCanonicalSeedList u).sum := by
    rw [←hRows y,(D y).row_child_sizes,hSeedLen y]
  have hProd : ((nativePgwLiteralSizes W T z.1).map (fun x=>(x.factorial:ℝ))).prod =
      ∏ x∈C.1,(((B x).card).factorial:ℝ) := by
    rw [←hRows y,(D y).row_child_factorials]
  change P.mass z.1*Q.mass z.2≤_
  have hQ : Q.mass z.2=1/(r.descFactorial C.1.card:ℝ) := by
    change 1/(Fintype.card (Fin C.1.card↪Fin r):ℝ)=_
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  rw [hQ,h,hLen,hSum,hProd]
  apply le_of_eq
  rw [div_mul_div_comm,mul_one,mul_comm (r.descFactorial C.1.card:ℝ)]

#print axioms native_pgw_canonical_row_of_replay_data
end
end JSP960.CriticalQuery.FixedSample


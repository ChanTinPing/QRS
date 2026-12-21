module

public import TrueFourCycleNativeFixedNamedChartRows
@[expose] public section

/-! Named charts have no hidden host-label entropy. For each
required marked ordinal one may omit its row or pick one of
the two active directions, and choose one of at most two
tag assignments for the resulting *fixed* two-edge set. -/
namespace JSP960.TrueFourCycle
noncomputable section
variable {A : Type*} [DecidableEq A]

def directedNamedTagPairs (s : Finset A) :=
  {p : A×A // p.1≠p.2 ∧ ({p.1,p.2}:Finset A)=s}

def directedNamedPairsEmbedding (s : Finset A) : directedNamedTagPairs s↪s := by
  let f : directedNamedTagPairs s→s := fun p=>⟨p.val.1,Eq.mp
    (congrArg (fun t : Finset A=>p.val.1∈t) p.property.2) (Finset.mem_insert_self _ _)⟩
  have hF : Function.Injective f := by
    intro a b he
    have h₁ : a.val.1=b.val.1 := congrArg Subtype.val he
    apply Subtype.ext
    apply Prod.ext h₁
    have hIn : a.val.2∈({b.val.1,b.val.2}:Finset A) := by
      have hE := a.property.2.trans b.property.2.symm
      exact Eq.mp (congrArg (fun t : Finset A=>a.val.2∈t) hE) (by simp)
    rcases Finset.mem_insert.mp hIn with hEq|hEq
    · exact ((a.property.1) (h₁.trans hEq.symm)).elim
    · exact Finset.mem_singleton.mp hEq
  exact ⟨f,hF⟩

instance directedNamedTagPairs_finite (s : Finset A) : Finite (directedNamedTagPairs s) :=
  Finite.of_injective _ (directedNamedPairsEmbedding s).injective

theorem directed_named_tag_pair_card_le (s : Finset A) (h : s.card≤2) :
    Nat.card (directedNamedTagPairs s)≤2 :=
  (Nat.card_le_card_of_injective _ (directedNamedPairsEmbedding s).injective).trans (by simpa using h)

def optionalNamedSite (S : Bool→Finset A) :=
  Option (Σ b : Bool,directedNamedTagPairs (S b))

theorem optional_named_site_card_le (S : Bool→Finset A) (h : ∀ b,(S b).card≤2) :
    Nat.card (optionalNamedSite S)≤5 := by
  classical
  letI (b : Bool) : Fintype (directedNamedTagPairs (S b)) := Fintype.ofFinite _
  unfold optionalNamedSite
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_sigma]
  have hB (b : Bool) : Fintype.card (directedNamedTagPairs (S b))≤2 := by
    rw [←Nat.card_eq_fintype_card]
    exact directed_named_tag_pair_card_le (S b) (h b)
  have hSum := Finset.sum_le_sum (s:=Finset.univ) (fun z _=>hB z)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul] at hSum
  omega

instance optionalNamedSite_finite (S : Bool→Finset A) : Finite (optionalNamedSite S) := by
  classical
  letI (b : Bool) : Fintype (directedNamedTagPairs (S b)) := Fintype.ofFinite _
  exact Finite.of_fintype (Option (Σ b : Bool,directedNamedTagPairs (S b)))

def namedLinePortfolio {I : Type*} (S : I→Bool→Finset A) :=
  (i : I) → optionalNamedSite (S i)

theorem named_line_portfolio_card_le {I : Type*} [Fintype I]
    (S : I→Bool→Finset A) (h : ∀ i b,(S i b).card≤2) :
    Nat.card (namedLinePortfolio S)≤5^(Fintype.card I) := by
  classical
  letI (i : I) : Fintype (optionalNamedSite (S i)) := Fintype.ofFinite _
  unfold namedLinePortfolio
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  rw [show (5:ℕ)^(Fintype.card I)=∏ _ : I,(5:ℕ) by simp]
  apply Finset.prod_le_prod'
  intro i _
  rw [←Nat.card_eq_fintype_card]
  exact optional_named_site_card_le (S i) (h i)

end
end JSP960.TrueFourCycle


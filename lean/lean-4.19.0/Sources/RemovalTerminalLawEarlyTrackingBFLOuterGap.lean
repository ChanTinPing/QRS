module

public import RemovalTerminalLawEarlyTrackingBFLGap
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

/-- The no-escape outer backward gap step. The selected set C already
contains the boundary pair. A short gap contributes one bonus edge;
a long gap uses the bounded older predecessor and either the next
selected label or the next gap to contribute three. -/
theorem noescape_outer_find_batch (M z : ℕ) (E : Finset Edge) (C : Finset ℕ)
    (par : ℕ→ℕ) (hz : z∈C) (h0 : 0∈C) (h1 : 1∈C)
    (hy : z-1∈C ∨ par z∈C)
    (hp : ∀ v, 2≤v → v≤z → par v+2≤v ∧ v≤par v+M)
    (hnext : ∀ v, 2≤v → v<z → par (v+1)=par v ∨ par (v+1)=v-1)
    (hchain : ∀ v, 2≤v → v≤z → (v∉C ∨ v-1∉C) → (v-1,v)∈E)
    (hold : ∀ v, 2≤v → v≤z → (v∉C ∨ par v∉C) → (par v,v)∈E)
    (hmissing : ∃ a, 2≤a ∧ a<z ∧ a∉C) :
    ∃ F : Finset ℕ, F.Nonempty ∧ Disjoint C F ∧ (∀ v∈F,2≤v ∧ v<z) ∧
      ((F.card≤M-1 ∧ (selectedInside C E).card+2*F.card+1≤(selectedInside (C∪F) E).card) ∨
        (selectedInside C E).card+2*F.card+3≤(selectedInside (C∪F) E).card) := by
  classical
  let W := (Finset.Ico 2 z).filter (fun a => a∉C)
  obtain ⟨a₀,ha₀,haz₀,hac₀⟩ := hmissing
  have haW : a₀∈W := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha₀,haz₀⟩,hac₀⟩
  let a := W.min' ⟨a₀,haW⟩
  have ham : a∈W := Finset.min'_mem W _
  obtain ⟨har,hac⟩ := Finset.mem_filter.mp ham
  obtain ⟨ha,haz⟩ := Finset.mem_Ico.mp har
  obtain ⟨b,hb,hab,hbz,hgap⟩ := nextSelected_after C a z hz haz
  have hpre : ∀ j<a,j∈C := by
    intro j hj
    by_cases h2 : 2≤j
    · by_contra hjc
      have hm : j∈W := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h2,by omega⟩,hjc⟩
      exact (Nat.not_lt_of_ge (Finset.min'_le W _ hm)) hj
    · have hj' : j=0∨j=1 := by omega
      rcases hj' with rfl|rfl <;> assumption
  let F₁ := Finset.Ico a b
  have hF₁ : ∀ v∈F₁,2≤v ∧ v<z := by
    intro v hv
    have hh := Finset.mem_Ico.mp hv
    omega
  have hD₁ : Disjoint C F₁ := bfl_single_gap_disjoint C a b hac hgap
  have hnF₁ : F₁.Nonempty := ⟨a,Finset.mem_Ico.mpr ⟨le_rfl,hab⟩⟩
  have hChainB : b-1∈F₁ := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have hBE : (b-1,b)∈E := by
    exact hchain b (by omega) hbz (Or.inr (fun h => Finset.disjoint_left.mp hD₁ h hChainB))
  have finish (F : Finset ℕ) (V : Finset Edge)
      (hd : Disjoint C F) (hf : ∀ v∈F,2≤v ∧ v<z)
      (hprior : ∀ v∈F,∀ x<v,x∈C∪F)
      (hV : ∀ e∈V,e∈E ∧ e.1∈F ∧ e.2∈C) :
      (selectedInside C E).card+2*F.card+V.card ≤ (selectedInside (C∪F) E).card := by
    refine bfl_gap_incoming_gain E C F par V hd ?_ ?_ ?_ hV
    · intro v hv
      have hh := (hp v (hf v hv).1 (hf v hv).2.le).1
      omega
    · intro v hv
      have hvc : v∉C := fun hc => Finset.disjoint_left.mp hd hc hv
      have hh := hf v hv
      exact ⟨hchain v hh.1 hh.2.le (Or.inl hvc),hprior v hv _ (by omega)⟩
    · intro v hv
      have hvc : v∉C := fun hc => Finset.disjoint_left.mp hd hc hv
      have hh := hf v hv
      have hpv := (hp v hh.1 hh.2.le).1
      exact ⟨hold v hh.1 hh.2.le (Or.inl hvc),hprior v hv _ (by omega)⟩
  by_cases hsmall : b-a≤M-1
  · refine ⟨F₁,hnF₁,hD₁,hF₁,Or.inl ⟨?_,?_⟩⟩
    · simpa [F₁,Nat.card_Ico] using hsmall
    · have H := finish F₁ ({(b-1,b)} : Finset Edge) hD₁ hF₁
        (bfl_single_gap_lower_labels C a b hpre) (by
          intro ed hed
          obtain rfl := Finset.mem_singleton.mp hed
          exact ⟨hBE,hChainB,hb⟩)
      simpa using H
  have hpb := hp b (by omega) hbz
  have hOldB : par b∈F₁ := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have hB2 : (par b,b)∈E := hold b (by omega) hbz
    (Or.inr (fun hh => Finset.disjoint_left.mp hD₁ hh hOldB))
  have hbl : b<z := by
    by_contra hh
    have he : b=z := by omega
    rcases hy with h|h
    · exact Finset.disjoint_left.mp hD₁ h (he ▸ hChainB)
    · exact Finset.disjoint_left.mp hD₁ h (he ▸ hOldB)
  have hbon (y d : ℕ) (hd : d≠b) :
      ({(b-1,b),(par b,b),(y,d)} : Finset Edge).card=3 := by
    have he1 : (b-1,b)∉({(par b,b),(y,d)} : Finset Edge) := by
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
      omega
    have he2 : (par b,b)∉({(y,d)} : Finset Edge) := by
      simp only [Finset.mem_singleton,Prod.mk.injEq]
      omega
    rw [Finset.card_insert_of_notMem he1,Finset.card_insert_of_notMem he2,Finset.card_singleton]
  by_cases hc : b+1∈C
  · have hOldC : par (b+1)∈F₁ := by
      rcases hnext b (by omega) hbl with hh|hh
      · rwa [hh]
      · rwa [hh]
    have hCE : (par (b+1),b+1)∈E := hold (b+1) (by omega) (by omega)
      (Or.inr (fun hh => Finset.disjoint_left.mp hD₁ hh hOldC))
    let V : Finset Edge := {(b-1,b),(par b,b),(par (b+1),b+1)}
    have hV : ∀ ed∈V, ed∈E ∧ ed.1∈F₁ ∧ ed.2∈C := by
      intro ed he
      simp only [V,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl
      · exact ⟨hBE,hChainB,hb⟩
      · exact ⟨hB2,hOldB,hb⟩
      · exact ⟨hCE,hOldC,hc⟩
    refine ⟨F₁,hnF₁,hD₁,hF₁,Or.inr ?_⟩
    have H := finish F₁ V hD₁ hF₁ (bfl_single_gap_lower_labels C a b hpre) hV
    have hVC : V.card=3 := hbon _ _ (by omega)
    rwa [hVC] at H
  · have hb1 : b+1<z := by
      by_contra hh
      exact hc ((show b+1=z by omega) ▸ hz)
    obtain ⟨d,hd,hbd,hdz,hgap'⟩ := nextSelected_after C (b+1) z hz hb1
    let F₂ := Finset.Ico (b+1) d
    let F := F₁∪F₂
    have hF : ∀ v∈F,2≤v ∧ v<z := by
      intro v hv
      rcases Finset.mem_union.mp hv with h|h
      · exact hF₁ v h
      · have hh := Finset.mem_Ico.mp h
        omega
    have hD : Disjoint C F := bfl_double_gap_disjoint C a b d hac hgap hc hgap'
    have hnF : F.Nonempty := ⟨hnF₁.choose,Finset.mem_union_left _ hnF₁.choose_spec⟩
    have hd1 : d-1∈F := Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    have hDE : (d-1,d)∈E := hchain d (by omega) hdz
      (Or.inr (fun hh => Finset.disjoint_left.mp hD hh hd1))
    let V : Finset Edge := {(b-1,b),(par b,b),(d-1,d)}
    have hV : ∀ ed∈V, ed∈E ∧ ed.1∈F ∧ ed.2∈C := by
      intro ed he
      simp only [V,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl
      · exact ⟨hBE,Finset.mem_union_left _ hChainB,hb⟩
      · exact ⟨hB2,Finset.mem_union_left _ hOldB,hb⟩
      · exact ⟨hDE,hd1,hd⟩
    refine ⟨F,hnF,hD,hF,Or.inr ?_⟩
    have H := finish F V hD hF (bfl_double_gap_lower_labels C a b d hb hpre) hV
    have hVC : V.card=3 := hbon _ _ (by omega)
    rwa [hVC] at H

end JSP960.RemovalTerminalLaw

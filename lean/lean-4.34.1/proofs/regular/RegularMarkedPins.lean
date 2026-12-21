module

public import RegularMarkedLocal
@[expose] public section

/-! A fixed finite prescription is tested before choosing which cycles
are allowed or forbidden. Its limiting edge kernel includes the factor 1/d. -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Marked

variable {W I Ω : Type} [Fintype W] [Fintype I] [DecidableEq I] [Fintype Ω] {d n : ℕ}

abbrev Pattern (n d : ℕ) := Pins (socket n d)
abbrev Kernel (d : ℕ) (W : Type) := Fin d → Fin d → W → W → ℝ
abbrev Mark (I W : Type) (n d : ℕ) := I → Pattern n d → (Fin n → W) → Prop

def weight (K : Kernel d W) (x : Fin n → W) (P : Pattern n d) :=
  ∏ e ∈ P, K e.1.2 e.2.2 (x e.1.1) (x e.2.1)

def pinned (m : socket n d → socket n d) (P : Pattern n d) :=
  ∀ e ∈ P, m e.1 = e.2

def hit (m : Ω → socket n d → socket n d) (tape : Ω → Fin n → W)
    (mark : Mark I W n d) : Test I Ω n d :=
  fun ω i P => pinned (m ω) P ∧ mark i P (tape ω)

def reads (P : Pattern n d) (f : (Fin n → W) → Prop) : Prop :=
  ∀ x y, (∀ v ∈ vertices P, x v = y v) → (f x ↔ f y)

def localWeight (K : Kernel d W) (P : Pattern n d) (f : (Fin n → W) → Prop)
    (x : Fin n → W) := if f x then weight K x P else 0

def checkAll (A : Families I n d) (mark : Mark I W n d) (x : Fin n → W) :=
  ∀ i, ∀ P ∈ A i, mark i P x

omit [Fintype W] in
theorem weight_reads (K : Kernel d W) (P : Pattern n d) :
    onSet (vertices P) (fun x => weight K x P) := by
  intro x y h
  refine prod_congr rfl fun e he => ?_
  rw [h _ (mem_union_left _ (mem_image_of_mem _ he)),
    h _ (mem_union_right _ (mem_image_of_mem _ he))]

omit [Fintype W] [DecidableEq I] in
theorem check_reads {A : Families I n d} {mark : Mark I W n d}
    (h : ∀ i, ∀ P ∈ A i, reads P (mark i P)) :
    reads (bundle A) (checkAll A mark) := by
  intro x y e
  unfold checkAll
  refine forall_congr' fun i => forall_congr' fun P => forall_congr' fun hp => ?_
  have sub : P ⊆ bundle A :=
    (subset_biUnion_of_mem id hp).trans
      (subset_biUnion_of_mem (fun j => (A j).biUnion id) (mem_univ i))
  exact h i P hp x y fun v hv => e v (vertices_mono sub hv)

omit [Fintype W] [DecidableEq I] [Fintype Ω] in
theorem hit_eq (m : Ω → socket n d → socket n d) (tape : Ω → Fin n → W)
    (mark : Mark I W n d) (A : Families I n d) (ω : Ω) :
    (∀ i, ∀ P ∈ A i, hit m tape mark ω i P) ↔
      pinned (m ω) (bundle A) ∧ checkAll A mark (tape ω) := by
  constructor
  · intro h
    refine ⟨?_,fun i P hp => (h i P hp).2⟩
    intro e he
    obtain ⟨i,_,hA⟩ := mem_biUnion.mp he
    obtain ⟨P,hP,hE⟩ := mem_biUnion.mp hA
    exact (h i P hP).1 _ hE
  · exact fun h i P hp => ⟨fun e he =>
      h.1 _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨P,hp,he⟩⟩),h.2 i P hp⟩

omit [DecidableEq I] in
theorem compatible_apart (A : Families I n d) (ha : apart A)
    (hc : ∀ i, ∀ P ∈ A i, Circuit P) : (endpoints (bundle A).toList).Nodup := by
  have aux (s : Finset (Item I n d)) (hs : s ⊆ items A) :
      (endpoints (s.biUnion fun a => a.2).toList).Nodup := by
    induction s using Finset.induction_on with
    | empty => simp [endpoints]
    | @insert a s ne ih =>
      rw [biUnion_insert]
      refine endpoints_union (hc _ _ (mem_items.mp (hs (mem_insert_self _ _)))).pins
        (ih fun _ h => hs (mem_insert_of_mem h)) ?_
      refine disjoint_left.mpr fun v hv hv' => ?_
      have dis (b) (hb : b ∈ s) : Disjoint (vertices a.2) (vertices b.2) :=
        ha (hs (mem_insert_self _ _)) (hs (mem_insert_of_mem hb)) (by rintro rfl; contradiction)
      rcases mem_union.mp hv' with hv'|hv'
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hv'
        obtain ⟨b,hb,hE⟩ := mem_biUnion.mp he
        exact disjoint_left.mp (dis b hb) hv (mem_union_left _ (mem_image_of_mem _ hE))
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hv'
        obtain ⟨b,hb,hE⟩ := mem_biUnion.mp he
        exact disjoint_left.mp (dis b hb) hv (mem_union_right _ (mem_image_of_mem _ hE))
  rw [← item_union]
  exact aux _ Subset.rfl

omit [DecidableEq I] in
theorem split_mean (π : W → ℝ) (hπ : ∑ x, π x = 1) (K : Kernel d W)
    (mark : Mark I W n d) (A : Families I n d) (ha : apart A)
    (hm : ∀ i, ∀ P ∈ A i, reads P (mark i P))
    (a : I → ℝ) (k : I → ℕ) (hk : ∀ i, (A i).card = k i)
    (one : ∀ i, ∀ P ∈ A i, mean π (localWeight K P (mark i P)) = a i) :
    mean π (localWeight K (bundle A) (checkAll A mark)) = ∏ i, a i^k i := by
  let f (z : Item I n d) := localWeight K z.2 (mark z.1 z.2)
  have dis : (items A : Set (Item I n d)).PairwiseDisjoint (fun z => z.2) := by
    intro z hz y hy ne
    exact disjoint_left.mpr fun e he he' =>
      disjoint_left.mp (ha hz hy ne) (show e.1.1 ∈ vertices z.2 from
        mem_union_left _ (mem_image_of_mem _ he)) (mem_union_left _ (mem_image_of_mem _ he'))
  have eq (x : Fin n → W) : localWeight K (bundle A) (checkAll A mark) x =
      ∏ z ∈ items A, f z x := by
    unfold localWeight
    split
    next h =>
      rw [weight,← item_union,prod_biUnion dis]
      exact prod_congr rfl fun z hz => (ite_eq_left (h z.1 z.2 (mem_items.mp hz))).symm
    next h =>
      unfold checkAll at h
      push Not at h
      obtain ⟨i,P,hp,bad⟩ := h
      exact (prod_eq_zero (show (⟨i,P⟩ : Item I n d) ∈ items A from mem_items.mpr hp)
        (ite_eq_right bad)).symm
  have loc (z) (hz : z ∈ items A) : onSet (vertices z.2) (f z) := by
    intro x y e
    unfold f localWeight
    have b : weight K x z.2 = weight K y z.2 := weight_reads K z.2 x y e
    rw [hm _ _ (mem_items.mp hz) x y e,b]
  rw [funext eq,mean_prod π hπ (items A) _ f ha loc,items,prod_sigma]
  refine prod_congr rfl fun i _ => ?_
  change (∏ P ∈ A i, mean π (localWeight K P (mark i P))) = _
  rw [prod_congr rfl (fun P hP => one i P hP),prod_const,hk]

section Sequence

variable {S : ℕ → Type} [∀ n, Fintype (S n)]
    (w : (n : ℕ) → S n → ℝ)
    (m : (n : ℕ) → S n → socket n d → socket n d)
    (tape : (n : ℕ) → S n → Fin n → W)
    (π : W → ℝ) (K : Kernel d W)

/-- No cycle counts or joint marks occur here. The bound is needed only for
bounded prescriptions. The local limit tests just the incident star words. -/
def PinLaw : Prop :=
  ∀ t : ℕ, ∃ (B : ℝ) (err : ℕ → ℝ), 0 ≤ B ∧ Tendsto err (admissible d) (𝓝 0) ∧
    ∀ᶠ n in admissible d, ∀ P : Pattern n d, P.card ≤ t → oriented P →
      (n:ℝ)^P.card * (∑ ω, if pinned (m n ω) P then w n ω else 0) ≤ B ∧
      ((endpoints P.toList).Nodup → ∀ f : (Fin n → W) → Prop, reads P f →
        |(n:ℝ)^P.card * (∑ ω, if pinned (m n ω) P ∧ f (tape n ω) then w n ω else 0) -
          mean π (localWeight K P f)| ≤ err n)

theorem local_of_pins (hw : ∀ n ω, 0 ≤ w n ω) (hπ : ∑ x, π x = 1)
    (law : PinLaw w m tape π K) (C : (n : ℕ) → Families I n d)
    (L : I → ℕ) (a : I → ℝ) (mark : (n : ℕ) → Mark I W n d)
    (hc : ∀ n i, ∀ P ∈ C n i, Circuit P ∧ P.card = L i)
    (ho : ∀ n, oriented (bundle (C n)))
    (loc : ∀ n i, ∀ P ∈ C n i, reads P (mark n i P))
    (one : ∀ n i, ∀ P ∈ C n i, mean π (localWeight K P (mark n i P)) = a i) :
    Local C L (fun n => hit (m n) (tape n) (mark n)) w a := by
  intro k
  obtain ⟨B,err,hB,he,h⟩ := law (totalSize L k)
  refine ⟨B,err,hB,he,?_⟩
  filter_upwards [h] with n hn
  have orientedA (A) (hs : A ∈ selections C k n) : oriented (bundle A) := by
    have sub : bundle A ⊆ bundle (C n) := by
      intro e he
      obtain ⟨i,hi,mA⟩ := mem_biUnion.mp he
      obtain ⟨P,hP,hE⟩ := mem_biUnion.mp mA
      have hC := (mem_powersetCard.mp (Fintype.mem_piFinset.mp hs i)).1 hP
      exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨P,hC,hE⟩⟩
    exact fun e hv hu => ho n e (sub hv) (sub hu)
  constructor
  · intro A hs
    have hm i := mem_powersetCard.mp (Fintype.mem_piFinset.mp hs i)
    have size := (size_bounds (A:=A) (k:=k)
      (fun i P hp => hc n i P ((hm i).1 hp)) (fun i => (hm i).2)).2
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (hn _ size (orientedA A hs)).1
    unfold mass
    refine sum_le_sum fun ω _ => ?_
    simp only [hit_eq]
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact (h₂ h₁.1).elim
    · exact hw _ _
    · exact le_rfl
  · intro A hs
    have sel := (mem_filter.mp hs).1
    have hm i := mem_powersetCard.mp (Fintype.mem_piFinset.mp sel i)
    have rd i P (hp : P ∈ A i) := loc n i P ((hm i).1 hp)
    obtain ⟨apart,size⟩ := maximal_apart (hc n) hs
    have nd := compatible_apart A apart (fun i P hp => (hc n i P ((hm i).1 hp)).1)
    have z := (hn _ size.le (orientedA A sel)).2 nd _ (check_reads rd)
    rw [size,split_mean π hπ K _ A apart rd a k (fun i => (hm i).2)
      (fun i P hp => one n i P ((hm i).1 hp))] at z
    simpa only [mass,hit_eq] using z

/-- Local estimates for fixed pins and a one-cycle computation imply all
joint marked factorial moments, allowing repeated lengths. -/
theorem factorial_of_pins (hw : ∀ n ω, 0 ≤ w n ω) (hπ : ∑ x, π x = 1)
    (law : PinLaw w m tape π K) (C : (n : ℕ) → Families I n d)
    (L : I → ℕ) (r a : I → ℝ) (mark : (n : ℕ) → Mark I W n d)
    (hl : ∀ i, 0 < L i)
    (hc : ∀ n i, ∀ P ∈ C n i, Circuit P ∧ P.card = L i)
    (ho : ∀ n, oriented (bundle (C n)))
    (count : ∀ n i (s : Finset (Fin n)),
      (((C n i).filter fun P => Disjoint (vertices P) s).card : ℝ) =
        fresh (L i) (n-s.card) * ((d:ℝ)^(L i) * r i))
    (unique : ∀ n i j P, P ∈ C n i → P ∈ C n j → ∀ x, mark n i P x → mark n j P x → i = j)
    (loc : ∀ n i, ∀ P ∈ C n i, reads P (mark n i P))
    (one : ∀ n i, ∀ P ∈ C n i, mean π (localWeight K P (mark n i P)) = a i) :
    FactorialLimits w (fun n => number (C n) (hit (m n) (tape n) (mark n)))
      (fun i => (d:ℝ)^(L i) * r i * a i) (admissible d) := by
  refine factorial C L r _ w a hl hc count hw
    (Eventually.of_forall fun n ω i j P hi hj h g => unique n i j P hi hj _ h.2 g.2) ?_
  exact local_of_pins w m tape π K hw hπ law C L a mark hc ho loc one

end Sequence

#print axioms factorial_of_pins
end Response.Regular.PairingLimit.Marked

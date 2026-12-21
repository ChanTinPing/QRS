module

public import Response.Cube.Paths
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
variable {d : ℕ} {τ : ℝ}

def rowOnly (K : Finset (Edge d)) (C : Finset (Finset (Edge d))) :=
  ∀ W ∈ C, ∃ e ∈ K, ∃ l, l ≠ e.val.1 ∧ W = others e l

theorem account_early (K : Finset (Edge d)) (hs : K.card ≤ 2) :
    accounted ∅ K ∅ := by
  rintro F ⟨x,i,k,hk,rfl⟩ h
  have c := (card_le_card h).trans hs
  rw [square_card hk x] at c
  omega

theorem early_scan_error (ht : 0 < τ) (hu : τ ≤ 1)
    (x : Vertex d) (a : Fin d) (S : Finset (Fin d)) (hS : a ∉ S)
    (H : Finset (Edge d)) (K : Fin d → Finset (Edge d))
    (C : Fin d → Finset (Finset (Edge d))) (ρ : ∀ k, Ranking (K k))
    (grow : ∀ k ∈ S, K k ⊆ H)
    (rec : ∀ k ∈ S, rowOnly (K k) (C k))
    (once : ∀ k ∈ S, unseen x a k (C k))
    (unk : ∀ k ∈ S, Disjoint (children x a k) (K k))
    (pos : ∀ k ∈ S, 0 < mass (clockSampling d τ ht.le hu) (transcript (K k) (ρ k) (C k))) :
    ∑ k ∈ S, |rate (clockSampling d τ ht.le hu) (transcript (K k) (ρ k) (C k))
      (children x a k) - τ^3| ≤
      S.card * (((rows H).card:ℝ) * 3 * τ^4) +
      ((rows H).card:ℝ) * ((H.card + (1:ℝ)) * 3) * τ^3 := by
  let D := fun k => shorten (K k) (C k)
  let T := fun k => transcript (K k) (ρ k) (C k)
  let M := clockSampling d τ ht.le hu
  have ex : ∀ k, ∃ P, k ∈ S →
      Bits τ (univ \ K k) P ∧ 0 < P (negative (D k)) ∧
      rate M (T k) (children x a k) = actual P (D k) (children x a k) := by
    intro k
    by_cases h : k ∈ S
    · obtain ⟨P,hp,b,e⟩ := transcript_kernel ht hu (K k) (ρ k) (C k) (pos k h)
      refine ⟨P,fun _ => ⟨hp,b,?_⟩⟩
      unfold rate M T D
      rw [e,sdiff_eq_self_of_disjoint (unk k h),mul_div_cancel_left₀ _ (pos k h).ne']
    · exact ⟨fun _ => 0,fun e => False.elim (h e)⟩
  choose P hP using ex
  have u : ∀ k ∈ S, children x a k ⊆ univ \ K k := by
    intro k hk e he
    exact mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (unk k hk) he⟩
  have v : ∀ k ∈ S, ∀ V ∈ D k, V ⊆ univ \ K k := by
    intro k _ V hv
    obtain ⟨W,_,rfl⟩ := mem_image.mp hv
    exact sdiff_subset_sdiff (subset_univ _) Subset.rfl
  have c := row_error ht.le hu x a S hS (rows H) H (fun _ => ∅) (by simp) K
    (fun k => univ \ K k) D P (fun k hk => (hP k hk).1) u v
    (fun k hk => (hP k hk).2.1)
  have provenance : ∀ k ∈ S, ∀ V ∈ D k, ¬Disjoint V (children x a k) →
      ∃ r ∈ rows H, ∃ l, l ≠ r.2 ∧ V = triple r l \ K k ∧ triple r l ≠ children x a k ∧
        (¬Disjoint (triple r l) (K k) → ¬Disjoint (triple r l) H ∨ l ∈ (∅ : Finset (Fin d))) := by
    intro k hk V hv _
    obtain ⟨W,hW,rfl⟩ := mem_image.mp hv
    obtain ⟨e,he,l,hl,rfl⟩ := rec k hk W hW
    refine ⟨(e.val.2,e.val.1),mem_image.mpr ⟨e,grow k hk he,rfl⟩,l,hl,rfl,?_,?_⟩
    · intro eq
      apply once k hk
      rw [← eq]
      exact hW
    · exact fun nd => .inl (fun g => nd (disjoint_of_subset_right (grow k hk) g))
  apply le_trans _ (c provenance)
  apply sum_le_sum
  intro k hk
  exact le_of_eq (congrArg (fun t => |t-τ^3|) (hP k hk).2.2)

theorem extra_global {K H : Finset (Edge d)} {x : Vertex d} {a k : Fin d}
    (ki : k ≠ a) (grow : K ⊆ H) (ex : extra x a k K) : k ∈ contacts x a (closure H) := by
  obtain ⟨F,e,hf,ne,full,ef,ec⟩ := ex
  let G := square x a k
  have hg : isSquare G := ⟨x,a,k,ki,rfl⟩
  have eg : e ∈ G := mem_insert_of_mem ec
  have sub : F.erase e ⊆ H := by
    intro p hp
    obtain ⟨pe,pf⟩ := mem_erase.mp hp
    apply grow
    exact (mem_union.mp (full pf)).resolve_right
      (fun pg => ne (square_linear hf hg pe pf ef pg eg))
  have size : 1 < (F.erase e).card := by
    have c : F.card = 4 := by
      obtain ⟨y,i,l,hl,rfl⟩ := hf
      exact square_card hl y
    rw [card_erase_of_mem ef,c]
    omega
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp size
  refine mem_filter.mpr ⟨by simp [ki],not_disjoint_iff.mpr ⟨e,ec,?_⟩⟩
  exact mem_biUnion.mpr ⟨p,sub hp,mem_biUnion.mpr ⟨q,sub hq,
    mem_filter.mpr ⟨mem_univ _,pq,F,hf,mem_of_mem_erase hp,mem_of_mem_erase hq,ef⟩⟩⟩

theorem early_abort_sum (ht : 0 < τ) (hu : τ ≤ 1)
    (x : Vertex d) (a : Fin d) (S : Finset (Fin d)) (hS : a ∉ S)
    (H : Finset (Edge d)) (K : Fin d → Finset (Edge d))
    (C : Fin d → Finset (Finset (Edge d))) (ρ : ∀ k, Ranking (K k))
    (grow : ∀ k ∈ S, K k ⊆ H)
    (bad : ∀ k ∈ S, ¬Disjoint (children x a k) (K k) ∨ extra x a k (K k))
    (incomplete : ∀ k ∈ S, ¬children x a k ⊆ K k)
    (pos : ∀ k ∈ S, 0 < mass (clockSampling d τ ht.le hu) (transcript (K k) (ρ k) (C k))) :
    ∑ k ∈ S, (rate (clockSampling d τ ht.le hu) (transcript (K k) (ρ k) (C k))
      (children x a k) + τ^3) ≤
      ((H.card:ℝ) + H.card*(H.card*4)) * (2*τ) := by
  have sub : S ⊆ contacts x a H ∪ contacts x a (closure H) := by
    intro k hk
    have ne : k ≠ a := fun e => hS (e ▸ hk)
    rcases bad k hk with nd|ex
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨by simp [ne],
        fun g => nd (disjoint_of_subset_right (grow k hk) g)⟩))
    · exact mem_union.mpr (.inr (extra_global ne (grow k hk) ex))
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (contacts_le x a H) ((contacts_le x a _).trans (closure_le H))))
  apply le_trans (b := ∑ _ ∈ S, 2*τ)
  · apply sum_le_sum
    intro k hk
    have u := rate_upper ht hu (K k) (ρ k) (C k) (pos k hk) (children x a k)
    have l := u.trans (pow_le_of_le_one ht.le hu
      (card_pos.mpr (sdiff_nonempty.mpr (incomplete k hk))).ne')
    linarith [pow_le_of_le_one ht.le hu (by decide : 3 ≠ 0)]
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (by positivity)

structure EarlyRow (S : Sampling d) where
  x : Vertex d
  a : Fin d
  good : Finset (Fin d)
  bad : Finset (Fin d)
  proper : a ∉ good ∪ bad
  Z : Finset (Edge d)
  K : Fin d → Finset (Edge d)
  C : Fin d → Finset (Finset (Edge d))
  ρ : ∀ k, Ranking (K k)
  grow : ∀ k ∈ good ∪ bad, K k ⊆ Z
  pos : ∀ k ∈ good ∪ bad, 0 < mass S (transcript (K k) (ρ k) (C k))
  record : ∀ k ∈ good, rowOnly (K k) (C k)
  once : ∀ k ∈ good, unseen x a k (C k)
  unknown : ∀ k ∈ good, Disjoint (children x a k) (K k)
  abort : ∀ k ∈ bad, ¬Disjoint (children x a k) (K k) ∨ extra x a k (K k)
  incomplete : ∀ k ∈ bad, ¬children x a k ⊆ K k

variable {S : Sampling d} {τ : ℝ}

def EarlyRow.realCost (s : EarlyRow S) (τ : ℝ) :=
  (∑ k ∈ s.good, |rate S (transcript (s.K k) (s.ρ k) (s.C k)) (children s.x s.a k) - τ^3|) +
  (∑ k ∈ s.bad, (rate S (transcript (s.K k) (s.ρ k) (s.C k)) (children s.x s.a k) + τ^3))


theorem early_row_bound (ht : 0 < τ) (hu : τ ≤ 1)
    (s : EarlyRow (clockSampling d τ ht.le hu))
    {B : ℕ} (cap : s.Z.card ≤ B) :
    s.realCost τ ≤ rowCost d 0 B τ := by
  have g := early_scan_error ht hu s.x s.a s.good
    (fun h => s.proper (mem_union.mpr (.inl h))) s.Z s.K s.C s.ρ
    (fun k hk => s.grow k (mem_union.mpr (.inl hk))) s.record s.once s.unknown
    (fun k hk => s.pos k (mem_union.mpr (.inl hk)))
  have b := early_abort_sum ht hu s.x s.a s.bad
    (fun h => s.proper (mem_union.mpr (.inr h))) s.Z s.K s.C s.ρ
    (fun k hk => s.grow k (mem_union.mpr (.inr hk))) s.abort s.incomplete
    (fun k hk => s.pos k (mem_union.mpr (.inr hk)))
  have count : (rows s.Z).card ≤ B := card_image_le.trans cap
  have size : s.good.card ≤ d := by simpa using card_le_univ s.good
  apply (add_le_add g b).trans
  simp only [rowCost,Nat.cast_zero,zero_mul,add_zero]
  have more : (s.Z.card:ℝ) ≤ (B:ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le cap
  gcongr

theorem early_budget {T : Region d} {t : QueryTree d} {B : ℕ}
    (ht : 0 < τ) (hu : τ ≤ 1) (valid : admissible t)
    (logs : ∀ r, Path (clockSampling d τ ht.le hu) T t r →
      ∃ n ≤ B, ∃ log : Fin n → EarlyRow (clockSampling d τ ht.le hu),
        (∀ k, (log k).Z.card ≤ B) ∧ r = ∑ k, (log k).realCost τ) :
    Budget (clockSampling d τ ht.le hu) T t (B * rowCost d 0 B τ) := by
  obtain ⟨r,p,w⟩ := worst_path (clockSampling d τ ht.le hu) T valid
  obtain ⟨n,cap,log,grow,eq⟩ := logs r p
  rw [eq] at w
  apply budget_mono w
  calc
    _ ≤ ∑ _k : Fin n, rowCost d 0 B τ := by
      exact sum_le_sum fun k _ => early_row_bound ht hu (log k) (grow k)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by unfold rowCost; positivity)

end Response.Cube

module

public import BoundProof.First45.CaseZ
public import FixedProof.LargeR.Unique
public import Joined.LargeK.Prefix

@[expose] public section

/-! From families of `k`-sets on `Fin n` to mirrored families of complements, and Theorem R in the original setting. -/
open Finset LastStretch One31

/-- All `k`-sets that miss exactly `K` points of `M`. The definition of `earlier work on this problem`. -/
def FranklLarge.rankSets {n : ℕ} (k K : ℕ) (M : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  univ.filter fun X => X.card = k ∧ (M \ X).card = K

namespace First45

variable {n r t k K m : ℕ}

/-- the mirror `x ↦ n - 1 - x` -/
def mir (A : Finset (Fin n)) : Finset ℕ := A.map ⟨fun x => n - 1 - x.val, fun x y h => by
  have := x.2; have := y.2; ext; change n - 1 - x.val = n - 1 - y.val at h; omega⟩

theorem mem_mir {A : Finset (Fin n)} {y : ℕ} : y ∈ mir A ↔ ∃ x ∈ A, n - 1 - x.val = y := by rw [mir, mem_map]; rfl
theorem mir_mem {A : Finset (Fin n)} {x : Fin n} : n - 1 - x.val ∈ mir A ↔ x ∈ A := by
  rw [mem_mir]
  constructor
  · rintro ⟨y, hy, h⟩
    have := x.2; have := y.2
    rwa [show x = y by ext; omega]
  · exact fun h => ⟨x, h, rfl⟩

theorem card_mir (A : Finset (Fin n)) : (mir A).card = A.card := card_map _
theorem mir_inj : Function.Injective (mir (n := n)) := map_injective _
theorem mir_sub (A : Finset (Fin n)) : mir A ⊆ range n := fun y hy => by
  obtain ⟨x, -, h⟩ := mem_mir.mp hy
  have := x.2; exact mem_range.mpr (by omega)

theorem mir_surj {S : Finset ℕ} (hS : S ⊆ range n) : ∃ A : Finset (Fin n), mir A = S := by
  refine ⟨univ.filter fun x => n - 1 - x.val ∈ S, ?_⟩
  ext y
  rw [mem_mir]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (mem_filter.mp hx).2
  · intro hy
    have := mem_range.mp (hS hy)
    refine ⟨⟨n-1-y, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rwa [show n - 1 - (n - 1 - y) = y by omega]
    · change n - 1 - (n - 1 - y) = y; omega

theorem mir_cut (A : Finset (Fin n)) (h : ℕ) : mir A \ range h = mir (A \ LargeK.suffix n h) := by
  ext y
  rw [mem_sdiff, mem_mir, mem_mir, mem_range]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h2⟩
    refine ⟨x, mem_sdiff.mpr ⟨hx, fun h => ?_⟩, rfl⟩
    have := LargeK.mem_suffix.mp h; have := x.2; omega
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
    rw [LargeK.mem_suffix] at h2
    exact ⟨⟨x, h1, rfl⟩, by omega⟩

/-- the mirrored complement -/
def co (X : Finset (Fin n)) : Finset ℕ := mir Xᶜ

theorem co_inj : Function.Injective (co (n := n)) := mir_inj.comp compl_injective

theorem co_card (X : Finset (Fin n)) : (co X).card = n - X.card := by rw [co, card_mir, card_compl, Fintype.card_fin]

/-- the missed points of a prefix are the labels outside `range (n - m)` -/
theorem co_cut (hm : m ≤ n) (X : Finset (Fin n)) : (co X \ range (n-m)).card = (FranklLarge.initial n m \ X).card := by
  rw [co, mir_cut, card_mir]
  congr 1
  ext x
  have := x.2
  simp only [mem_sdiff, mem_compl, LargeK.mem_suffix, FranklLarge.initial, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩

theorem co_surj {S : Finset ℕ} (hS : S ⊆ range n) : ∃ X : Finset (Fin n), co X = S := by
  obtain ⟨A, h⟩ := mir_surj hS
  exact ⟨Aᶜ, by rw [co, compl_compl, h]⟩

theorem mem_frankl' {M X : Finset (Fin n)} : X ∈ FranklLarge.frankl k K M ↔ X.card = k ∧ (M \ X).card ≤ K := by
  simp [FranklLarge.frankl]

theorem image_model (hk : k ≤ n) (hm : m ≤ n) :
    (FranklLarge.frankl k K (FranklLarge.initial n m)).image co = model n (n-k) (n-m) K := by
  ext S
  rw [mem_image, mem_model]
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨h1, h2⟩ := mem_frankl'.mp hX
    exact ⟨mir_sub _, by rw [co_card, h1], by rwa [co_cut hm]⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨X, rfl⟩ := co_surj h1
    have := card_le_univ X
    rw [Fintype.card_fin] at this
    rw [co_card] at h2; rw [co_cut hm] at h3
    exact ⟨X, mem_frankl'.mpr ⟨by omega, h3⟩, rfl⟩

theorem image_rank (hk : k ≤ n) (hm : m ≤ n) :
    (FranklLarge.rankSets k K (FranklLarge.initial n m)).image co = rk n (n-k) (n-m) K := by
  ext S
  rw [mem_image, mem_rk]
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_filter.mp hX).2
    exact ⟨mir_sub _, by rw [co_card, h1], by rwa [co_cut hm]⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨X, rfl⟩ := co_surj h1
    have := card_le_univ X
    rw [Fintype.card_fin] at this
    rw [co_card] at h2; rw [co_cut hm] at h3
    exact ⟨X, mem_filter.mpr ⟨mem_univ _, by omega, h3⟩, rfl⟩

theorem right_co {F : Finset (Finset (Fin n))} (hs : FranklLarge.Shifted F) : LargeK.Right (F.image compl) := by
  intro A hA i hi j hij hj
  obtain ⟨X, hX, rfl⟩ := mem_image.mp hA
  refine mem_image.mpr ⟨insert i (X.erase j), hs X hX i j hij (by simpa using hj) (by simpa using hi), ?_⟩
  ext z
  simp only [mem_compl, mem_insert, mem_erase, not_or, not_and]
  simp only [mem_compl] at hi hj
  by_cases h1 : z = j
  · subst h1; simp [hij.ne']
  · by_cases h2 : z = i
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- **Lemma 2.1** and the change of labels -/
theorem fam_co {F : Finset (Finset (Fin n))} (ht : t ≤ n) (hF : FranklLarge.Admissible r t k F) (hs : FranklLarge.Shifted F) :
    Fam r t n (n-k) (F.image co) where
  sub S hS := by obtain ⟨X, -, rfl⟩ := mem_image.mp hS; exact mir_sub _
  card S hS := by obtain ⟨X, hX, rfl⟩ := mem_image.mp hS; rw [co_card, hF.1 X hX]
  left S hS x hx y hy hyn := by
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hS
    obtain ⟨i, hi, rfl⟩ := mem_mir.mp hx
    have := i.2
    have hj := right_co hs Xᶜ (mem_image_of_mem _ hX) i hi ⟨n-1-y, by omega⟩ (Fin.lt_def.mpr (by change i.val < n-1-y; omega)) (fun h => hyn (by
      have := mir_mem.mpr h
      change n-1-(n-1-y) ∈ _ at this
      rwa [show n-1-(n-1-y) = y by omega] at this))
    obtain ⟨Z, hZ, h⟩ := mem_image.mp hj
    refine mem_image.mpr ⟨Z, hZ, ?_⟩
    rw [co, h, mir, map_insert, map_erase]
    change insert (n-1-(n-1-y)) _ = _
    rw [show n-1-(n-1-y) = y by omega]; rfl
  wit X hX := by
    choose Z hZ h using fun i => mem_image.mp (hX i)
    have hu : LargeK.UnionBound (n - t) (fun _ : Fin r => F.image compl) := by
      intro X hX
      have h2 := hF.2 (fun i => (X i)ᶜ) fun i => by
        obtain ⟨Y, hY, h⟩ := mem_image.mp (hX i); rw [← h, compl_compl]; exact hY
      have h3 : univ.biUnion X = (univ.filter fun x => ∀ j, x ∈ (X j)ᶜ)ᶜ := by ext z; simp
      rw [h3, card_compl, Fintype.card_fin]; omega
    obtain ⟨c, hc, h2⟩ := LargeK.prefix_of_right (fun _ => right_co hs) hu (fun i => (Z i)ᶜ) fun i => mem_image_of_mem _ (hZ i)
    refine ⟨c, hc, ?_⟩
    have h3 : ∑ i, (X i \ range c).card = ∑ i, ((Z i)ᶜ \ LargeK.suffix n c).card :=
      sum_congr rfl fun i _ => by rw [← h i, co, mir_cut, card_mir]
    rw [h3]; change c + ∑ i, ((Z i)ᶜ \ LargeK.suffix n c).card ≤ n - t at h2; omega

theorem mis_eq {P g : ℕ} (hP : P ≤ n) (hK : K ≤ n - P) (hg : g ≤ P) (D : Finset (Finset ℕ)) :
    mis n P K g D * (rk n (K+g) P K).card = ((rk n (K+g) P K) \ D).card := by
  classical
  rw [← filter_notMem_eq_sdiff, card_filter_ind, sum_rk_avg hP hK hg, card_rk hP, mis]
  push_cast; ring

/-- **Theorem R.** Recovery from one dense rank for shifted families. -/
theorem recovery (α : ℝ) (a0 : 0 < α) (a1 : α ≤ 1/4) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ r₀ : ℕ, ∀ r t k d n K : ℕ,
    r₀ ≤ r → r ≤ 100*t → k + d = n → K < d → t + r*K < n →
    (r:ℝ) * K ≤ (1 - 2*α) * (t + r*K) → (1 + 2*α) * (n - (t + r*K)) ≤ r * (d - K) → (d:ℝ) - K ≤ 3/5 * (n - (t + r*K)) →
    ∀ F : Finset (Finset (Fin n)), FranklLarge.Admissible r t k F → FranklLarge.Shifted F →
    (1 - δ₀) * (FranklLarge.rankSets k K (FranklLarge.initial n (t + r*K))).card ≤
      ((F ∩ FranklLarge.rankSets k K (FranklLarge.initial n (t + r*K))).card : ℝ) →
    F.card ≤ (FranklLarge.frankl k K (FranklLarge.initial n (t + r*K))).card ∧
    (F.card = (FranklLarge.frankl k K (FranklLarge.initial n (t + r*K))).card → F = FranklLarge.frankl k K (FranklLarge.initial n (t + r*K))) := by
  classical
  obtain ⟨δ₀, h0, r₀, H⟩ := theoremR α a0 a1
  refine ⟨δ₀, h0, r₀, fun r t k d n K hr ht hn hK hm H1 H2 H3 F hF hs hden => ?_⟩
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_lt hK
  obtain ⟨P, hP⟩ := Nat.exists_eq_add_of_lt hm
  have hP0 : n - (t+r*K) = P+1 := by omega
  have hPr : (n:ℝ) - (t + r*K) = ((P+1:ℕ):ℝ) := by rw [hP]; push_cast; ring
  have hgr : ((K+g+1:ℕ):ℝ) - K = ((g+1:ℕ):ℝ) := by push_cast; ring
  rw [hPr, hgr] at H2 H3
  have hnk : n - k = K + (g+1) := by omega
  have hfam := fam_co (by omega) hF hs
  have hrk := image_rank (K := K) (show k ≤ n by omega) hm.le
  have hmo := image_model (K := K) (show k ≤ n by omega) hm.le
  rw [hnk] at hfam hrk hmo; rw [hP0] at hrk hmo
  have hgP : g+1 ≤ P+1 := by
    have : ((g+1:ℕ):ℝ) ≤ ((P+1:ℕ):ℝ) := H3.trans (by have : (0:ℝ) ≤ ((P+1:ℕ):ℝ) := Nat.cast_nonneg _; linarith)
    exact_mod_cast this
  have hKK : K ≤ n - (P+1) := by
    have h0 : 1 ≤ r ∨ r = 0 := by omega
    rcases h0 with h0 | h0
    · have := Nat.le_mul_of_pos_left K h0; omega
    · subst h0
      have h5 : (0:ℝ) < (P+1:ℕ) := by positivity
      have : (1 + 2*α) * ((P+1:ℕ):ℝ) ≤ 0 := by simpa using H2
      nlinarith
  have hrc : (FranklLarge.rankSets k K (FranklLarge.initial n (t + r*K))).card = (rk n (K+(g+1)) (P+1) K).card := by
    rw [← hrk, card_image_of_injective _ co_inj]
  have hpos : (0:ℝ) < (rk n (K+(g+1)) (P+1) K).card := by
    rw [card_rk (by omega)]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hKK) (Nat.choose_pos hgP)
  have hmis : mis n (P+1) K (g+1) (F.image co) ≤ δ₀ := by
    have h1 := mis_eq (n := n) (show P+1 ≤ n by omega) hKK hgP (F.image co)
    have h2 : ((rk n (K+(g+1)) (P+1) K) \ F.image co).card + (F ∩ FranklLarge.rankSets k K (FranklLarge.initial n (t + r*K))).card =
        (rk n (K+(g+1)) (P+1) K).card := by
      rw [← card_image_of_injective _ co_inj, image_inter _ _ co_inj, hrk, inter_comm, card_sdiff_add_card_inter]
    have h3 : (((rk n (K+(g+1)) (P+1) K) \ F.image co).card : ℝ) + (F ∩ FranklLarge.rankSets k K (FranklLarge.initial n (t + r*K))).card =
        (rk n (K+(g+1)) (P+1) K).card := by exact_mod_cast h2
    rw [hrc] at hden
    have h4 : mis n (P+1) K (g+1) (F.image co) * (rk n (K+(g+1)) (P+1) K).card ≤ δ₀ * (rk n (K+(g+1)) (P+1) K).card := by
      rw [h1]; linarith
    exact le_of_mul_le_mul_right h4 hpos
  have h := H r t n K (g+1) (P+1) (F.image co) hr ht (by omega) (by omega) H1 H2 H3 hfam hmis
  rw [← hmo, card_image_of_injective _ co_inj, card_image_of_injective _ co_inj] at h
  exact ⟨h.1, fun e => image_injective co_inj (h.2 e)⟩

end First45

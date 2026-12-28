module

public import FixedProof.Scores.L39D
public import FixedProof.Last.Cutoff

@[expose] public section

/-!
# From permutations that keep `[m]` to pairs of orders

`avg n m`, `chain`, `cutoff` of `Last` in terms of `E2`, `im`, `co`.
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {n m d K L r : ℕ}

/-- `[m]` and its complement -/
abbrev IU (n m : ℕ) : Finset (Fin n) := inside n m
abbrev OV (n m : ℕ) : Finset (Fin n) := (inside n m)ᶜ

theorem mem_IU {x : Fin n} : x ∈ IU n m ↔ x.val < m := by simp [IU, inside]
theorem mem_OV {x : Fin n} : x ∈ OV n m ↔ m ≤ x.val := by simp [OV, inside]

theorem card_IU (h : m ≤ n) : (IU n m).card = m := by
  have := card_seg' (n := n) (lo := 0) (hi := m) h
  have e : IU n m = univ.filter fun x : Fin n => 0 ≤ x.val ∧ x.val < m := by ext x; simp [IU, inside]
  rw [e, this]; simp

theorem card_OV (h : m ≤ n) : (OV n m).card = n - m := by
  rw [OV, card_compl, Fintype.card_fin, card_IU h]

/-- the labels in increasing order -/
def oU (h : m ≤ n) : Od (IU n m) where
  toFun i := ⟨⟨i.val, by have := i.2; have := card_IU h; omega⟩, mem_IU.2 (by have := i.2; have := card_IU h; simp only; omega)⟩
  invFun x := ⟨x.1.val, by have := mem_IU.1 x.2; have := card_IU h; omega⟩
  left_inv i := rfl
  right_inv x := rfl

def oV (h : m ≤ n) : Od (OV n m) where
  toFun i := ⟨⟨m + i.val, by have := i.2; have := card_OV h; omega⟩, mem_OV.2 (by simp)⟩
  invFun x := ⟨x.1.val - m, by have := mem_OV.1 x.2; have := card_OV h; have := x.1.2; omega⟩
  left_inv i := by ext; simp
  right_inv x := by have := mem_OV.1 x.2; ext; simp; omega

theorem sides_U (σ : sides n m) (x : Fin n) : σ.1 x ∈ IU n m ↔ x ∈ IU n m := by rw [mem_IU, mem_IU]; exact σ.2 x
theorem sides_V (σ : sides n m) (x : Fin n) : σ.1 x ∈ OV n m ↔ x ∈ OV n m := by
  rw [OV, mem_compl, mem_compl, not_iff_not]; exact sides_U σ x

/-- the two orders of a permutation -/
def wU (h : m ≤ n) (σ : sides n m) : Od (IU n m) := (oU h).trans (σ.1.subtypePerm fun x => (sides_U σ x))
def wV (h : m ≤ n) (σ : sides n m) : Od (OV n m) := (oV h).trans (σ.1.subtypePerm fun x => (sides_V σ x))

theorem wU_val (h : m ≤ n) (σ : sides n m) (i : Fin (IU n m).card) : (wU h σ i : Fin n) = σ.1 (oU h i) := rfl
theorem wV_val (h : m ≤ n) (σ : sides n m) (i : Fin (OV n m).card) : (wV h σ i : Fin n) = σ.1 (oV h i) := rfl

theorem orders_bij (h : m ≤ n) : Function.Bijective fun σ : sides n m => (wU h σ, wV h σ) := by
  constructor
  · intro σ τ hh
    simp only [Prod.mk.injEq] at hh
    apply Subtype.ext; ext1 x
    by_cases hx : x ∈ IU n m
    · have := congrArg (fun w : Od (IU n m) => (w ((oU h).symm ⟨x, hx⟩) : Fin n)) hh.1
      simpa [wU_val] using this
    · have hx' : x ∈ OV n m := mem_compl.2 hx
      have := congrArg (fun w : Od (OV n m) => (w ((oV h).symm ⟨x, hx'⟩) : Fin n)) hh.2
      simpa [wV_val] using this
  · rintro ⟨w, w'⟩
    let g : Fin n → Fin n := fun x => if hx : x ∈ IU n m then w ((oU h).symm ⟨x, hx⟩) else w' ((oV h).symm ⟨x, mem_compl.2 hx⟩)
    have g1 : ∀ x (hx : x ∈ IU n m), g x = w ((oU h).symm ⟨x, hx⟩) := fun x hx => dif_pos hx
    have g2 : ∀ x (hx : x ∈ OV n m), g x = w' ((oV h).symm ⟨x, hx⟩) := fun x hx => dif_neg (mem_compl.1 hx)
    have s1 : ∀ x, g x ∈ IU n m ↔ x ∈ IU n m := by
      intro x
      by_cases hx : x ∈ IU n m
      · rw [g1 x hx]; exact iff_of_true (w _).2 hx
      · rw [g2 x (mem_compl.2 hx)]; exact iff_of_false (mem_compl.1 (w' _).2) hx
    have inj : Function.Injective g := by
      intro x y hxy
      by_cases hx : x ∈ IU n m
      · have hy : y ∈ IU n m := by rw [← s1, ← hxy, s1]; exact hx
        rw [g1 x hx, g1 y hy] at hxy
        have := (oU h).symm.injective (w.injective (Subtype.ext hxy))
        exact congrArg Subtype.val this
      · have hy : y ∉ IU n m := by rw [← s1, ← hxy, s1]; exact hx
        rw [g2 x (mem_compl.2 hx), g2 y (mem_compl.2 hy)] at hxy
        have := (oV h).symm.injective (w'.injective (Subtype.ext hxy))
        exact congrArg Subtype.val this
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g ((Finite.injective_iff_bijective).1 inj)
    have hσ : σ ∈ sides n m := fun x => by have := s1 x; rw [mem_IU, mem_IU] at this; exact this
    refine ⟨⟨σ, hσ⟩, Prod.ext ?_ ?_⟩
    · ext1 i; apply Subtype.ext
      show g (oU h i) = w i
      rw [g1 _ (oU h i).2]; simp
    · ext1 i; apply Subtype.ext
      show g (oV h i) = w' i
      rw [g2 _ (oV h i).2]; simp

/-- **The bridge.** -/
theorem avg_E2 (h : m ≤ n) (Φ : Equiv.Perm (Fin n) → ℝ) (Ψ : Od (IU n m) → Od (OV n m) → ℝ) (hh : ∀ σ : sides n m, Φ σ.1 = Ψ (wU h σ) (wV h σ)) :
    avg n m Φ = E2 (IU n m) (OV n m) Ψ := by
  rw [avg_eq]; unfold E2
  rw [Fintype.expect_bijective _ (orders_bij h) (fun σ : sides n m => Φ σ.1) (fun w => Ψ w.1 w.2) fun σ => hh σ]
  rw [← univ_product_univ]
  exact expect_product _ _ _

/-- the parts of a chain -/
theorem chain_parts (h : m ≤ n) (σ : sides n m) {l : ℤ} (h0 : 0 ≤ (K : ℤ) + l) (h1 : (K : ℤ) + l ≤ d) :
    chain m d σ.1 (rank K l) = (wU h σ).im (pI _ K l) ∪ (wV h σ).im (pO _ ((d : ℤ) - K) l) := by
  have hr : ((rank K l : ℕ) : ℤ) = K + l := Int.toNat_of_nonneg h0
  ext y
  simp only [chain, start, mem_image, mem_filter, mem_univ, true_and, mem_union, Od.im, pI, pO, mem_iv]
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · have hm : x ∈ IU n m := mem_IU.2 hx.1
      refine .inl ⟨(oU h).symm ⟨x, hm⟩, ?_, by rw [wU_val]; simp⟩
      have : (((oU h).symm ⟨x, hm⟩ : Fin _) : ℕ) = x.val := rfl
      rw [this]; omega
    · have hm : x ∈ OV n m := mem_OV.2 hx.1
      refine .inr ⟨(oV h).symm ⟨x, hm⟩, ?_, by rw [wV_val]; simp⟩
      have : (((oV h).symm ⟨x, hm⟩ : Fin _) : ℕ) = x.val - m := rfl
      rw [this]; omega
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · refine ⟨oU h i, .inl ?_, (wU_val h σ i).symm⟩
      have : ((oU h i : Fin n) : ℕ) = i.val := rfl
      have := i.2; have := card_IU h
      omega
    · refine ⟨oV h i, .inr ?_, (wV_val h σ i).symm⟩
      have : ((oV h i : Fin n) : ℕ) = m + i.val := rfl
      omega

/-- the test of a family -/
def famT (n m : ℕ) (B L : ℤ) (F : Finset (Finset (Fin n))) (l : ℤ) (X Y : Finset (Fin n)) : Prop :=
  l ≤ -B ∨ l ≤ L ∧ X ⊆ IU n m ∧ Y ⊆ OV n m ∧ X ∪ Y ∈ F

theorem famT_nest {F : Finset (Finset (Fin n))} (hF : Shifted F) {B L : ℤ} (hB : 0 ≤ B) (hL : 0 ≤ L) : Nest (OV n m) B L (famT n m B L F) := by
  refine ⟨?_, fun l X Y h => .inl h, fun l X Y h h' => ?_⟩
  · rintro l X Y x y hx hy hyY (h | ⟨h1, h2, h3, h4⟩)
    · exact .inl (by linarith)
    · refine .inr ⟨by linarith, (erase_subset _ _).trans h2, insert_subset hy h3, ?_⟩
      have hx' := mem_IU.1 (h2 hx)
      have hy' := mem_OV.1 hy
      have hyX : y ∉ X := fun h => by have := mem_IU.1 (h2 h); omega
      have hxY : x ∉ Y := fun h => by have := mem_OV.1 (h3 h); omega
      have := hF _ h4 x y (Fin.lt_def.2 (by omega)) (mem_union_left _ hx) (by rw [mem_union]; tauto)
      have e : X.erase x ∪ insert y Y = insert y ((X ∪ Y).erase x) := by
        ext z; simp only [mem_union, mem_erase, mem_insert]
        by_cases hz : z = x
        · subst hz; tauto
        · tauto
      rwa [e]
  · rcases h' with h' | h' <;> [linarith; linarith [h'.1]]

/-- Condition (ii) for a feasible family -/
theorem famT_noCover {F : Finset (Finset (Fin n))} {t : ℕ} (hF : Feasible r t F) (h : m ≤ n) (hm : m = t + r * K) {B L e : ℤ} :
    NoCover r (IU n m) (OV n m) B K e (famT n m B L F) := by
  rintro ⟨l, X, Y, -, h1, h2, h3⟩
  have mem : ∀ i, X i ∪ Y i ∈ F := fun i => by
    obtain ⟨a, -, -, -, -, b⟩ := h1 i
    rcases b with b | b
    · linarith
    · exact b.2.2.2
  have key := hF (fun i => X i ∪ Y i) mem
  have sub : (univ.biUnion fun i => X i ∪ Y i)ᶜ ⊆ IU n m \ univ.biUnion X := by
    intro z hz
    rw [mem_compl, mem_biUnion] at hz
    push Not at hz
    have hz1 : z ∉ univ.biUnion X := by
      rw [mem_biUnion]; rintro ⟨i, hi, hiz⟩; exact hz i hi (mem_union_left _ hiz)
    have hz2 : z ∉ univ.biUnion Y := by
      rw [mem_biUnion]; rintro ⟨i, hi, hiz⟩; exact hz i hi (mem_union_right _ hiz)
    refine mem_sdiff.2 ⟨?_, hz1⟩
    by_contra hc
    exact hz2 (h3 (mem_compl.2 hc))
  have c := card_le_card sub
  rw [card_compl, Fintype.card_fin] at c
  rw [card_IU h] at h2
  have hm' : (m : ℤ) = t + r * K := by exact_mod_cast hm
  omega

/-- the clipped cutoff of a family -/
theorem cutoff_co {F : Finset (Finset (Fin n))} (h : m ≤ n) (σ : sides n m) (hK : (r - 1) * L ≤ K) (hd : K + L ≤ d) :
    cutoff r m d K L F σ.1 = co (famT n m (((r - 1) * L : ℕ) : ℤ) L F) K ((d : ℤ) - K) (((r - 1) * L : ℕ) : ℤ) L (wU h σ) (wV h σ) := by
  unfold cutoff co cut
  push_cast
  congr 3
  refine filter_congr fun l hl => ?_
  have hl' := mem_Ioc.1 hl
  have hK' : ((r - 1 : ℕ) : ℤ) * L ≤ K := by exact_mod_cast hK
  rw [chain_parts h σ (by linarith) (by have : (K : ℤ) + L ≤ d := by exact_mod_cast hd
                                        linarith)]
  constructor
  · intro hh; exact .inr ⟨hl'.2, Od.im_sub _ _, Od.im_sub _ _, hh⟩
  · rintro (hh | hh)
    · linarith
    · exact hh.2.2.2

end Last

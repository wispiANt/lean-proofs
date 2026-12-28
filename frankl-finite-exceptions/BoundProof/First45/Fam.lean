module

public import BoundProof.First45.Partner

@[expose] public section

open Finset LastStretch One31
namespace First45

/-- A shifted admissible family of `d`-subsets of `range n`. The last field is the conclusion of Lemma 2.1 (witness). -/
structure Fam (r t n d : ℕ) (D : Finset (Finset ℕ)) : Prop where
  sub : ∀ X ∈ D, X ⊆ range n
  card : ∀ X ∈ D, X.card = d
  left : ∀ X ∈ D, ∀ x ∈ X, ∀ y < x, y ∉ X → insert y (X.erase x) ∈ D
  wit : ∀ X : Fin r → Finset ℕ, (∀ i, X i ∈ D) → ∃ h ≤ n, h + ∑ i, (X i \ range h).card + t ≤ n

/-- the `d`-sets with exactly `j` labels in the block `[P, n)` -/
def rk (n d P j : ℕ) : Finset (Finset ℕ) := ((range n).powersetCard d).filter fun X => (X \ range P).card = j

/-- the `d`-sets with at most `K` labels in the block `[P, n)` -/
def model (n d P K : ℕ) : Finset (Finset ℕ) := ((range n).powersetCard d).filter fun X => (X \ range P).card ≤ K

variable {n d P j K g a i w : ℕ} {X A G : Finset ℕ}

theorem mem_rk : X ∈ rk n d P j ↔ X ⊆ range n ∧ X.card = d ∧ (X \ range P).card = j := by
  unfold rk; rw [mem_filter, mem_powersetCard, and_assoc]
theorem mem_model : X ∈ model n d P K ↔ X ⊆ range n ∧ X.card = d ∧ (X \ range P).card ≤ K := by
  unfold model; rw [mem_filter, mem_powersetCard, and_assoc]

theorem un_sdiff (hA : A ⊆ Ico P n) (hG : G ⊆ range P) : (A ∪ G) \ range P = A := by
  ext x; simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact h
    · exact absurd (hG h) h'
  · intro h; exact ⟨.inl h, fun h' => by have := mem_Ico.mp (hA h); have := mem_range.mp h'; omega⟩

theorem un_inter (hA : A ⊆ Ico P n) (hG : G ⊆ range P) : (A ∪ G) ∩ range P = G := by
  ext x; simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨h | h, h'⟩
    · have := mem_Ico.mp (hA h); have := mem_range.mp h'; omega
    · exact h
  · intro h; exact ⟨.inr h, hG h⟩

theorem un_disj (hA : A ⊆ Ico P n) (hG : G ⊆ range P) : Disjoint A G :=
  disjoint_left.mpr fun x h h' => by have := mem_Ico.mp (hA h); have := mem_range.mp (hG h'); omega

theorem un_mem (hP : P ≤ n) (hA : A ⊆ Ico P n) (hAc : A.card = a) (hG : G ⊆ range P) (hGc : G.card = g) :
    A ∪ G ∈ rk n (a+g) P a := by
  refine mem_rk.mpr ⟨union_subset (fun x hx => ?_) (hG.trans (range_mono hP)), ?_, by rw [un_sdiff hA hG, hAc]⟩
  · exact mem_range.mpr (mem_Ico.mp (hA hx)).2
  · rw [card_union_of_disjoint (un_disj hA hG), hAc, hGc]

theorem split_set (hX : X ⊆ range n) : X \ range P ⊆ Ico P n ∧ (X \ range P) ∪ (X ∩ range P) = X := by
  constructor
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
    exact mem_Ico.mpr ⟨by rw [mem_range] at h2; omega, mem_range.mp (hX h1)⟩
  · exact sdiff_union_inter X _

theorem rk_parts (h : X ∈ rk n (a+g) P a) : (X \ range P).card = a ∧ (X ∩ range P).card = g := by
  obtain ⟨-, h2, h3⟩ := mem_rk.mp h
  have := card_sdiff_add_card_inter X (range P)
  exact ⟨h3, by omega⟩

/-- a sum over a rank as a double sum -/
theorem sum_rk (hP : P ≤ n) (f : Finset ℕ → ℝ) : ∑ X ∈ rk n (a+g) P a, f X =
    ∑ G ∈ (range P).powersetCard g, ∑ A ∈ (Ico P n).powersetCard a, f (A ∪ G) := by
  rw [← sum_product']
  refine sum_bij' (fun X _ => (X ∩ range P, X \ range P)) (fun p _ => p.2 ∪ p.1) ?_ ?_ ?_ ?_ ?_
  · intro X hX
    obtain ⟨h1, h2⟩ := rk_parts hX
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, h2⟩,
      mem_powersetCard.mpr ⟨(split_set (mem_rk.mp hX).1).1, h1⟩⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    obtain ⟨h1, h1'⟩ := mem_powersetCard.mp h1
    obtain ⟨h2, h2'⟩ := mem_powersetCard.mp h2
    exact un_mem hP h2 h2' h1 h1'
  · intro X hX
    exact (split_set (mem_rk.mp hX).1).2
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    obtain ⟨h1, h1'⟩ := mem_powersetCard.mp h1
    obtain ⟨h2, h2'⟩ := mem_powersetCard.mp h2
    exact Prod.ext (un_inter h2 h1) (un_sdiff h2 h1)
  · intro X hX
    change f X = f (_ ∪ _)
    rw [(split_set (mem_rk.mp hX).1).2]

theorem sum_rk_avg (hP : P ≤ n) (ha : a ≤ n - P) (hg : g ≤ P) (f : Finset ℕ → ℝ) : ∑ X ∈ rk n (a+g) P a, f X =
    ((n-P).choose a * P.choose g : ℝ) * avg (range P) g (fun G => avg (Ico P n) a fun A => f (A ∪ G)) := by
  rw [sum_rk hP]
  have h1 := choose_pos' (V := Ico P n) (a := a) (by rwa [Nat.card_Ico])
  have h2 := choose_pos' (V := range P) (a := g) (by rwa [card_range])
  unfold avg
  rw [Nat.card_Ico] at h1 ⊢; rw [card_range] at h2 ⊢
  rw [← sum_div]; field_simp

theorem card_rk (hP : P ≤ n) : (rk n (a+g) P a).card = (n-P).choose a * P.choose g := by
  have h := sum_rk (a := a) (g := g) hP (fun _ => 1)
  simp only [sum_const, card_powersetCard, card_range, Nat.card_Ico, nsmul_eq_mul, mul_one] at h
  have : ((rk n (a+g) P a).card : ℝ) = (((n-P).choose a * P.choose g : ℕ) : ℝ) := by rw [h]; push_cast; ring
  exact_mod_cast this

theorem card_filter_ind (S : Finset (Finset ℕ)) (Q : Finset ℕ → Prop) [DecidablePred Q] :
    ((S.filter Q).card : ℝ) = ∑ X ∈ S, ind (Q X) := by
  rw [card_filter]; push_cast
  refine sum_congr rfl fun A _ => ?_
  by_cases h : Q A
  · rw [ind_of h, ite_eq_left h]
  · rw [ind_not h, ite_eq_right h]

/-- the `d`-sets of rank `a` with at least `i` labels among the first `w` labels of the block -/
def Sw (n d P a i w : ℕ) : Finset (Finset ℕ) := (rk n d P a).filter fun X => i ≤ (X ∩ Ico P (P+w)).card

theorem card_Sw (hP : P ≤ n) (hw : w ≤ n - P) (hi : i ≤ a) :
    (Sw n (a+g) P a i w).card ≤ w.choose i * (n-P-i).choose (a-i) * P.choose g := by
  have h : ((Sw n (a+g) P a i w).card : ℝ) ≤ ((w.choose i * (n-P-i).choose (a-i) * P.choose g : ℕ) : ℝ) := by
    unfold Sw
    rw [card_filter_ind, sum_rk hP]
    have h1 : ∀ G ∈ (range P).powersetCard g, ∑ A ∈ (Ico P n).powersetCard a, ind (i ≤ ((A ∪ G) ∩ Ico P (P+w)).card) ≤
        ((w.choose i * (n-P-i).choose (a-i) : ℕ) : ℝ) := by
      intro G hG
      have hG := (mem_powersetCard.mp hG).1
      have h2 : ∑ A ∈ (Ico P n).powersetCard a, ind (i ≤ ((A ∪ G) ∩ Ico P (P+w)).card) =
          ∑ A ∈ (Ico P n).powersetCard a, ind (i ≤ (A ∩ Ico P (P+w)).card) := by
        refine sum_congr rfl fun A _ => ?_
        congr 3
        ext x; simp only [mem_inter, mem_union, mem_Ico]
        constructor
        · rintro ⟨h | h, h'⟩
          · exact ⟨h, h'⟩
          · have := mem_range.mp (hG h); omega
        · rintro ⟨h, h'⟩; exact ⟨.inl h, h'⟩
      rw [h2, ← card_filter_ind]
      have h3 := card_many (S := Ico P n) (T := Ico P (P+w)) (Ico_subset_Ico_right (by omega)) hi
      rw [Nat.card_Ico, Nat.card_Ico, Nat.add_sub_cancel_left] at h3
      exact Nat.cast_le.mpr h3
    refine (sum_le_sum h1).trans_eq ?_
    rw [sum_const, card_powersetCard, card_range, nsmul_eq_mul]; push_cast; ring
  exact_mod_cast h

/-- the count relative to `W = C(M,K) C(P,g)`: rank `K + j`, at least `j + l` labels in the window -/
theorem Sw_ratio (hP : P ≤ n) (hw : w ≤ n - P) {l : ℕ} (hl : l ≤ K) (hj : j ≤ g) (hK : K ≤ n - P) (hg : g ≤ P)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (h1 : (K:ℝ) ≤ ρ * ((n-P : ℕ) - K)) (h2 : (g:ℝ) ≤ σ * (P - g)) :
    ((Sw n (K+g) P (K+j) (j+l) w).card : ℝ) ≤ w.choose (j+l) * ρ^l * σ^j * ((n-P).choose K * P.choose g) := by
  have h := card_Sw (n := n) (P := P) (g := g-j) hP hw (show j+l ≤ K+j by omega)
  rw [show K + j + (g-j) = K+g by omega, show K+j-(j+l) = K-l by omega] at h
  have h' : ((Sw n (K+g) P (K+j) (j+l) w).card : ℝ) ≤ w.choose (j+l) * (n-P-(j+l)).choose (K-l) * P.choose (g-j) := by exact_mod_cast h
  have k1 : ((n-P-(j+l)).choose (K-l) : ℝ) ≤ ρ^l * (n-P).choose K :=
    le_trans (by exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le _ _)) (choose_low hρ hK h1 l hl)
  have k2 := choose_low hσ hg h2 j hj
  calc _ ≤ _ := h'
    _ ≤ w.choose (j+l) * (ρ^l * (n-P).choose K) * (σ^j * P.choose g) := by gcongr
    _ = _ := by ring

end First45

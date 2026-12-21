module

public import Many.Exchange

@[expose] public section

open Finset
namespace EF
variable {n r d : ℕ} {A : Family n} {w p : ℝ}

lemma Tight.cutoff (h : Tight r d A) (small : ∀ Y : PointSet n, Y.card < d → Y ∈ A)
    {x : Fin n} (hs : rank A d = ({x}ᶜ : PointSet n).powersetCard d) :
    ∀ Z ∈ A, Z.card ≤ d := by
  intro Z hz
  by_contra! large
  have room := h.room
  have hd := h.hd
  obtain ⟨S,sz,cs⟩ := exists_subset_card_eq large
  obtain ⟨W,sw,ws,cw⟩ := exists_subsuperset_card_eq
    (show {x} \ S ⊆ Sᶜ from fun _ a => mem_compl.mpr (mem_sdiff.mp a).2)
    (show ({x} \ S).card ≤ d-1 by
      have le := card_le_card (show {x} \ S ⊆ ({x} : PointSet n) from sdiff_subset)
      rw [card_singleton] at le; omega)
    (by rw [card_compl,Fintype.card_fin]; omega)
  have hx : x ∈ S ∪ W := by
    by_cases e : x ∈ S
    · exact mem_union_left _ e
    exact mem_union_right _ (sw (by simp [e]))
  have dj : Disjoint S W := disjoint_left.mpr fun _ hs hw => mem_compl.mp (ws hw) hs
  have ce : (S ∪ W)ᶜ.card = (r-2)*d := by
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint dj,cs,cw,h.hn,Nat.sub_mul]
    omega
  obtain ⟨B,hb,bl,cov⟩ := tile d (r-2) _ ce
  have all : B ⊆ A := by
    intro Y hy
    obtain ⟨cy,sy⟩ := bl Y hy
    have sub : Y ⊆ ({x}ᶜ : PointSet n) := by
      intro a ha
      refine mem_compl.mpr ?_
      intro he
      rw [mem_singleton] at he
      subst a
      exact mem_compl.mp (sy ha) hx
    have : Y ∈ rank A d := hs.symm ▸ mem_powersetCard.mpr ⟨sub,cy⟩
    exact (mem_filter.mp this).1
  refine h.safe (insert Z (insert W B))
    (insert_subset hz (insert_subset (small W (by omega)) all)) ?_ ?_
  · have := card_insert_le Z (insert W B)
    have := card_insert_le W B
    have := h.hr
    omega
  intro a
  by_cases ha : a ∈ S ∪ W
  · rcases mem_union.mp ha with e|e
    · exact ⟨Z,by simp,sz e⟩
    exact ⟨W,by simp,e⟩
  obtain ⟨Y,hy,ha⟩ := cov a (mem_compl.mpr ha)
  exact ⟨Y,by simp [hy],ha⟩

def cut (A : Family n) (k : ℕ) := A.filter fun Y => Y.card ≤ k

lemma gap (hw : 0 < w) (hs : w < 1/2^n) (A : Family n) (k : ℕ) :
    weight w A < weight w (cut A k) + w^k := by
  have he : w*2^n < 1 := (lt_div_iff₀ (by positivity)).mp hs
  have h1 : w ≤ 1 := le_of_lt (lt_of_le_of_lt
    (le_mul_of_one_le_right hw.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) he)
  let B := A.filter fun Y => ¬ Y.card ≤ k
  have hb : B.card ≤ 2^n := by simpa using card_le_univ B
  have e : weight w (cut A k) + weight w B = weight w A :=
    sum_filter_add_sum_filter_not _ _ _
  rw [← e]
  apply add_lt_add_right
  calc
    _ ≤ ∑ _Y ∈ B, w^(k+1) := sum_le_sum fun Y hy =>
      pow_le_pow_of_le_one hw.le h1 (Nat.lt_of_not_ge (mem_filter.mp hy).2)
    _ = (B.card : ℝ) * w^(k+1) := by simp
    _ ≤ 2^n * w^(k+1) := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)
    _ < w^k := by rw [pow_succ]; linarith [mul_lt_mul_of_pos_left he (pow_pos hw k)]

lemma wtMono (hw : 0 < w) {B : Family n} (s : A ⊆ B) :
    weight w A ≤ weight w B := sum_le_sum_of_subset_of_nonneg s fun _ _ _ => by positivity

lemma splitRank (hd : 0 < d) (A : Family n) (w : ℝ) :
    weight w (cut A d) = weight w (cut A (d-1)) + (rank A d).card * w^d := by
  have e : cut A d = cut A (d-1) ∪ rank A d := by
    ext Y; simp only [cut,rank,mem_filter,mem_union]; rw [← and_or_left]; exact and_congr_right fun _ => by omega
  have dj : Disjoint (cut A (d-1)) (rank A d) := by
    refine disjoint_left.mpr fun Y hy hz => ?_
    have := (mem_filter.mp hy).2
    have := (mem_filter.mp hz).2
    omega
  rw [e,weight,sum_union dj]
  congr 1
  calc
    _ = ∑ _Y ∈ rank A d, w^d := sum_congr rfl fun Y hy => by rw [(mem_filter.mp hy).2]
    _ = _ := by simp

lemma forced (hd : 0 < d) (hw : 0 < w) (hs : w < 1/2^n)
    (hi : S w n (d-1) + ((n-1).choose d : ℝ)*w^d ≤ weight w A) :
    (∀ Y : PointSet n, Y.card < d → Y ∈ A) ∧ (n-1).choose d ≤ (rank A d).card := by
  let L := low (univ : PointSet n) (d-1)
  have eq : weight w L = S w n (d-1) := by simp [L,weight_low]
  have sub : cut A (d-1) ⊆ L := fun Y hy => mem_low.mpr ⟨subset_univ _,(mem_filter.mp hy).2⟩
  have he : w*2^n < 1 := (lt_div_iff₀ (by positivity)).mp hs
  have h1 : w ≤ 1 := le_of_lt (lt_of_le_of_lt
    (le_mul_of_one_le_right hw.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) he)
  rw [← eq] at hi
  constructor
  · intro Y hy
    by_contra hn
    have sub' := insert_subset (show Y ∈ L from mem_low.mpr ⟨subset_univ _,by omega⟩) sub
    have le := wtMono hw sub'
    rw [weight,sum_insert (by simp [cut,hn]),← weight] at le
    have := gap hw hs A (d-1)
    have pw := pow_le_pow_of_le_one hw.le h1 (show Y.card ≤ d-1 by omega)
    linarith [show 0 ≤ ((n-1).choose d : ℝ)*w^d by positivity]
  · by_contra! h
    have g := gap hw hs A d
    rw [splitRank hd] at g
    have c : ((rank A d).card : ℝ) + 1 ≤ (n-1).choose d := by exact_mod_cast h
    linarith [wtMono hw sub,mul_le_mul_of_nonneg_right c (pow_pos hw d).le]
end EF

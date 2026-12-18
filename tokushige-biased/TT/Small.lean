module

public import TT.Six

@[expose] public section

/-! Adapted from the companion two-point proof, the two-point module Base. Small supports. -/
namespace TT.Six
open Finset Cells
noncomputable section
abbrev Rows := Fin 3 → Family 6
variable {F : Rows} {i j k : Fin 3}

theorem suffix_mono {a b : ℕ} (h : a ≤ b) : suffix a ⊆ suffix b := by
  intro x hx
  simp only [suffix,mem_filter] at *
  exact ⟨mem_univ _,by omega⟩

theorem contained {E : Family 6} (hd : Downward E) (hr : Right E)
    {X} (hx : X ∈ E) : X ⊆ suffix (len E) := by
  rw [← support_eq hr]
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,hd _ hx _ (singleton_subset_iff.mpr hi)⟩

theorem supplied {E : Family 6} (hr : Right E) {a : ℕ} (ha : a ≤ len E)
    {x} (hx : x ∈ suffix a) : {x} ∈ E := by
  have ht := suffix_mono ha hx
  rw [← support_eq hr] at ht
  exact (mem_filter.mp ht).2

theorem allowed_sub (hc : UnionBound 3 F) (hd : ∀ i, Downward (F i))
    (hr : ∀ i, Right (F i)) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b c : ℕ} (hi : len (F i) ≤ a) (hj : b ≤ len (F j)) (hk : c ≤ len (F k)) :
    F i ⊆ allowed a b c := by
  intro X hx
  refine mem_filter.mpr ⟨mem_univ _,(contained (hd i) (hr i) hx).trans (suffix_mono hi),?_⟩
  intro y hy z hz
  let W := fun l => if l = i then X else if l = j then {y} else ({z} : PointSet 6)
  have all : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by omega
  have h : ∀ l, W l ∈ F l := by
    intro l
    rcases all l with rfl|rfl|rfl
    · simpa [W] using hx
    · simpa [W,hij.symm] using supplied (hr _) hj hy
    · simpa [W,hik.symm,hjk.symm] using supplied (hr _) hk hz
  apply le_trans _ (hc W h)
  apply card_le_card
  intro x hx
  simp only [mem_union,mem_singleton] at hx
  rcases hx with (hx|rfl)|rfl
  · exact mem_biUnion.mpr ⟨i,mem_univ _,by simpa [W] using hx⟩
  · exact mem_biUnion.mpr ⟨j,mem_univ _,by simp [W,hij.symm]⟩
  exact mem_biUnion.mpr ⟨k,mem_univ _,by simp [W,hik.symm,hjk.symm]⟩

def val6 (E : Family 6) := normPow (e 6) (mass Q E)

theorem pairs {E G : Family 6} (h : PairBound E G) (he : ∅ ∈ E) (hg : ∅ ∈ G)
    (hx : ∀ X ∈ E, X.card ≤ 2) (hy : ∀ Y ∈ G, Y.card ≤ 2) :
    val6 E + val6 G ≤ 2*(12203/10000) := by
  have ht : mass Q E + mass Q G ≤ 6323/10000 := by
    refine pair_cutoff (m := 3) (by decide) (by decide) h he hg
      (fun X hX => Nat.lt_succ_of_le (hx _ hX)) (fun Y hY => Nat.lt_succ_of_le (hy _ hY)) ?_
    intro i hi j hj hij
    have cert : ∀ i j : Fin 3, i.val+j.val ≤ 3 →
        10000*(bill 6 (i.val+1)+bill 6 (j.val+1)) ≤ 6323*grid^6 := by decide +kernel
    apply (add_le_add (bill_bound (n := 6) (r := i+1) (by omega))
      (bill_bound (n := 6) (r := j+1) (by omega))).trans
    rw [← add_div,div_le_div_iff₀ (by unfold grid; positivity) (by norm_num),mul_comm _ 10000]
    exact_mod_cast cert ⟨i,hi⟩ ⟨j,hj⟩ hij
  have hp := P_pos
  have x := mass_nonneg Q_pos.le Q_lt_one.le E
  have y := mass_nonneg Q_pos.le Q_lt_one.le G
  have aux : mass Q E/P^3 + mass Q G/P^3 ≤ 2*(12203/10000)^3 := by
    rw [← add_div,div_le_iff₀ (by positivity)]
    exact ht.trans (le_trans (by norm_num [lo]) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold lo; positivity) bracket.1 3) (by norm_num)))
  have hh := halves (div_nonneg x (pow_nonneg hp.le 3)) (div_nonneg y (pow_nonneg hp.le 3))
    (epos 6).le (exponent_range 6).2.le aux
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact upRoot (d := 3) (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem cube_sub {E : Family 6} (hd : Downward E) (hr : Right E)
    {a : ℕ} (h : len E ≤ a) : E ⊆ cube a :=
  fun _ hx => mem_filter.mpr ⟨mem_univ _,(contained hd hr hx).trans (suffix_mono h)⟩

theorem high {a : ℕ} {E G H : Family 6} (ha : a ≤ 1) (hs : a ≤ len G)
    (he : E ⊆ cube a) (hg : Downward G) (hr : Right G)
    (ht : ∀ X ∈ H, ∀ Y ∈ G, (X ∪ suffix a ∪ Y).card ≤ 3)
    (h0 : ∅ ∈ G) (hx : ∃ X ∈ H, 3 ≤ (X ∪ suffix a).card) :
    val6 E + val6 G + val6 H < 3 := by
  have inc (X) (hX : X ∈ H) (hc : 3 ≤ (X ∪ suffix a).card) : support G ⊆ X ∪ suffix a := by
    intro u hu
    have hh := ht X hX _ (mem_filter.mp hu).2
    have eq := eq_of_subset_of_card_le subset_union_left (hh.trans hc)
    rw [eq]
    simp
  have hh : H ⊆ top a (len G) := by
    intro X hX
    have h := ht X hX ∅ h0
    rw [union_empty] at h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases lt_or_ge (X ∪ suffix a).card 3 with h'|h'
    · exact .inl (by omega)
    exact .inr ⟨le_antisymm h h',by rw [← support_eq hr]; exact inc X hX h'⟩
  obtain ⟨X,hX,hc⟩ := hx
  have hb : len G ≤ 3 := (card_le_card (inc X hX hc)).trans (by
    simpa using ht X hX ∅ h0)
  have hG := cube_sub hg hr (le_refl (len G))
  generalize len G = b at *
  unfold val6
  interval_cases a <;> interval_cases b
  · linarith only [test_bound c0 he,test_bound c0 hG,test_bound t00 hh]
  · linarith only [test_bound c0 he,test_bound c1 hG,test_bound t01 hh]
  · linarith only [test_bound c0 he,test_bound c2 hG,test_bound t02 hh]
  · linarith only [test_bound c0 he,test_bound c3 hG,test_bound t03 hh]
  · linarith only [test_bound c1 he,test_bound c1 hG,test_bound t11 hh]
  · linarith only [test_bound c1 he,test_bound c2 hG,test_bound t12 hh]
  · linarith only [test_bound c1 he,test_bound c3 hG,test_bound t13 hh]
end
end TT.Six

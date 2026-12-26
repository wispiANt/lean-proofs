module

public import CrossUniform.Slots

@[expose] public section

open Finset
namespace CrossUniform.Orders
variable {α : Type} [DecidableEq α] {m a h : ℕ} {L : ℕ → α}
    {D T : Finset α → Prop} {W d : ℕ → ℚ}

def Up (T : Finset α → Prop) := ∀ X Y, X ⊆ Y → T X → T Y

omit [DecidableEq α] in
open Classical in
noncomputable def hit (T : Finset α → Prop) (X : Finset α) : ℚ := if T X then 1 else 0

omit [DecidableEq α] in
theorem hit_le {P Q : Finset α → Prop} {X Y : Finset α} (imp : P X → Q Y) :
    hit P X ≤ hit Q Y := by
  unfold hit; split <;> split <;> norm_num
  grind

theorem Up.incl' (ht : Up T) (L : ℕ → α) : Up (incl L T) :=
  fun _ _ h => ht _ _ (insert_subset_insert _ h)

noncomputable def density : (m : ℕ) → (ℕ → α) → (Finset α → Prop) → ℕ → ℚ
  | 0, _, T, _ => hit T ∅
  | m+1, L, T, b =>
    let c := (b:ℚ)/(m+1)
    c * density m (rest L) (incl L T) (b-1) +
      (1-c) * density m (rest L) T b

theorem density_full (m : ℕ) (L : ℕ → α) (T : Finset α → Prop) :
    density m L T m = hit T ((range m).image L) := by
  induction m generalizing L T with
  | zero => simp [density]
  | succ m ih =>
    have e : insert (L 0) ((range m).image (rest L)) = (range (m+1)).image L := by
      ext x
      simp only [mem_insert,mem_image,mem_range,rest]
      constructor
      · rintro (rfl|⟨i,hi,rfl⟩)
        · exact ⟨0,by omega,rfl⟩
        · exact ⟨i+1,by omega,rfl⟩
      · rintro ⟨_|i,hi,rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨i,by omega,rfl⟩
    have hp : (m:ℚ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [density,← e,Nat.add_sub_cancel,ih]
    simp [div_self hp,hit,incl]
    rfl

theorem density_empty (m : ℕ) (L : ℕ → α) (ht : Up T) (b : ℕ) (hb : b ≤ m) :
    hit T ∅ ≤ density m L T b := by
  induction m generalizing L T b with
  | zero => exact le_rfl
  | succ m ih =>
    by_cases e : b = m+1
    · subst b; rw [density_full]; exact hit_le (ht _ _ (empty_subset _))
    rw [density]
    have h1 := ih (rest L) (ht.incl' L) (b-1) (by omega)
    have h2 := ih (rest L) ht b (by omega)
    have hh : hit T ∅ ≤ hit (incl L T) ∅ := hit_le (ht _ _ (empty_subset _))
    have hp : (0:ℚ) < m+1 := by exact_mod_cast Nat.succ_pos m
    have hc := div_nonneg (Nat.cast_nonneg b : (0:ℚ) ≤ b) hp.le
    have hc' : (b:ℚ)/(m+1) ≤ 1 := (div_le_iff₀ hp).mpr (by rw [one_mul]; exact_mod_cast hb)
    linarith only [mul_le_mul_of_nonneg_left (hh.trans h1) hc,
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hc')]

noncomputable def test (m : ℕ) (L : ℕ → α) (T : Finset α → Prop) (a : ℕ) (o : Code m) :=
  hit T (pref m L o a)

noncomputable def weight (m : ℕ) (L : ℕ → α) (D : Finset α → Prop) (W : ℕ → ℚ) (o : Code m) :=
  W (rank m L D o)

theorem sum_slots (hl : Distinct (m+1) L) (hd : Down D) (hf : Favors (m+1) L D)
    (ha : a ≤ m+1) (W : ℕ → ℚ) (T : Finset α → Prop) (p : ℚ) :
    let x := rank m (rest L) D
    let y := rank m (rest L) (incl L D)
    let f := test m (rest L) (incl L T) (a-1)
    let g := test m (rest L) T a
    slack (space (m+1)) (weight (m+1) L D W) (test (m+1) L T a) p =
      ∑ o ∈ space m, (total (m+1) W (x o) (y o)*p -
        (early a (x o) (y o) W * f o + (total (m+1) W (x o) (y o)-early a (x o) (y o) W)*g o)) := by
  intro x y f g
  unfold slack
  change (∑ q ∈ (space m ×ˢ range (m+1) : Finset (Code m × ℕ)),
    weight (m+1) L D W q * (p - test (m+1) L T a q)) = _
  rw [sum_product]
  apply sum_congr rfl
  intro o ho
  have hx : x o ≤ m+1 := rank_le ..
  rw [← slot_test ha hx W (f o) (g o),← slot_total hx W, sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  unfold weight
  rw [rank_insert hl hd hf o ho j (mem_range.mp hj),mul_sub]
  unfold test
  by_cases e : j < a
  · rw [ite_eq_left e,pref,ite_eq_left e]
    rfl
  · rw [ite_eq_right e,pref,ite_eq_right e]
    rfl


noncomputable def loss (m : ℕ) (L : ℕ → α) (D T : Finset α → Prop) (W : ℕ → ℚ) (a h : ℕ) :=
  slack (space m) (weight m L D W) (test m L T a) (density m L T (a+h))

theorem domination_step (hh : 0 < h) (he : a ≠ 0) (ha' : a+h < m+1)
    (hl : Distinct (m+1) L) (hd : Down D) (hf : Favors (m+1) L D)
    (ht : Up T) (hg : Favors (m+1) L T) (hw : Weights (m+1) h W d)
    (ih : ∀ {D T : Finset α → Prop} {i : ℕ}, i+h ≤ m → Down D → Favors m (rest L) D →
      Up T → Favors m (rest L) T → 0 ≤ loss m (rest L) D T (child (m+1) W) i h) :
    0 ≤ loss (m+1) L D T W a h ∧ (loss (m+1) L D T W a h = 0 →
      (gap (m+1) h a (W a) (W (a+1)-W a) ≠ 0 →
        ∀ o ∈ space m, test m (rest L) T a o = test m (rest L) (incl L T) (a-1) o) ∧
      loss m (rest L) (trunc L D (m+1)) (incl L T) (child (m+1) W) (a-1) h = 0 ∧
      loss m (rest L) (trunc L D (m+1)) T (child (m+1) W) a h = 0) := by
    have ha := ha'.le
    let x := rank m (rest L) D
    let y := rank m (rest L) (incl L D)
    let Z (o : Code m) := total (m+1) W (x o) (y o)
    let E (o : Code m) := early a (x o) (y o) W
    let c := ((a+h:ℕ):ℚ)/(m+1)
    have aux (P : Finset α → Prop) (hp : Up P) (hp' : Favors m (rest L) P)
        (i : ℕ) (hi : i+h ≤ m) :
        let z := slack (space m) Z (test m (rest L) P i) (density m (rest L) P (i+h))
        0 ≤ z ∧ (z = 0 → loss m (rest L) (trunc L D (m+1)) P (child (m+1) W) i h = 0) := by
      intro z
      let U (o : Code m) (b : ℕ) := weight m (rest L) (trunc L D b) (child (m+1) W) o
      have eq (o : Code m) (ho : o ∈ space m) : Z o = blend (tail d) (U o) (m+1) := by
        have heq : U o = fun b => child (m+1) W (max (y o) (min (x o) b)) := by
          funext b
          exact congrArg (child (m+1) W) (rank_trunc hl hd o ho b)
        rw [heq]
        obtain ⟨h1,h2⟩ := section_ranks hl hd hf o ho
        exact (hw.mix (rank_le ..) h1 h2).symm
      have eq' : slack (space m) Z (test m (rest L) P i) (density m (rest L) P (i+h)) =
          slack (space m) (fun o => blend (tail d) (U o) (m+1))
            (test m (rest L) P i) (density m (rest L) P (i+h)) :=
        sum_congr rfl fun o ho => by rw [eq o ho]
      let f b := loss m (rest L) (trunc L D b) P (child (m+1) W) i h
      have hn (b : ℕ) (_ : b ≤ m+1) : 0 ≤ f b :=
        ih hi (hd.trunc' L b) (hf.trunc' hl b) hp hp'
      have hp := hw.tail_pos (m+1) le_rfl
      have bound : tail d (m+1) * f (m+1) ≤ z := by
        unfold z
        rw [eq',blend_slack]
        exact blend_pos_bound _ f _ rfl hw.tail_decr hn
      have hnn := hn (m+1) le_rfl
      refine ⟨(mul_nonneg hp.le hnn).trans bound,fun eq => le_antisymm ?_ hnn⟩
      apply le_of_mul_le_mul_left _ hp
      rw [mul_zero]
      exact bound.trans eq.le
    have hm : (0:ℚ) < m+1 := by exact_mod_cast Nat.succ_pos m
    have hc : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) hm.le
    have hc' : c ≤ 1 := (div_le_iff₀ hm).mpr (by rw [one_mul]; exact_mod_cast ha)
    have h1 := aux (incl L T) (ht.incl' L) (hg.incl' hl) (a-1) (by omega)
    have h2 := aux T ht hg.drop a (by omega)
    have hearly (o : Code m) (_ : o ∈ space m) : E o ≤ c*Z o := by
      have hu := (early_bound (y := y o) hw hh (by omega : 0 < a) ha'
        (show x o ≤ m+1 from rank_le ..)).1
      rw [Nat.cast_add (m) 1,Nat.cast_one] at hu
      exact hu
    have hshift (o : Code m) (ho : o ∈ space m) :
        test m (rest L) T a o ≤ test m (rest L) (incl L T) (a-1) o := by
      apply hit_le
      have hp := hg.prefix hl o ho (a-1) (by omega)
      rwa [show a-1+1 = a by omega] at hp
    have result := (split_bound _ Z E _ _ _ _ c hc hc' hearly hshift h1.1 h2.1)
    unfold loss
    rw [sum_slots hl hd hf (by omega : a ≤ m+1),density]
    rw [show a+h-1 = a-1+h by omega,sum_sub_distrib]

    refine ⟨sub_nonneg.mpr result.1,fun eq => ?_⟩
    obtain ⟨hs,u,v⟩ := result.2 (sub_eq_zero.mp eq).symm
    have hc0 : 0 < c := div_pos (by exact_mod_cast (by omega : 0 < a+h)) hm
    have hc1 : c < 1 := (div_lt_iff₀ hm).mpr (by rw [one_mul]; exact_mod_cast ha')
    refine ⟨?_,h1.2 ((mul_eq_zero.mp u).resolve_left hc0.ne'),
      h2.2 ((mul_eq_zero.mp v).resolve_left (sub_pos.mpr hc1).ne')⟩
    intro hg' o ho
    apply (hshift o ho).eq_of_not_lt
    intro hlt
    have hb := (early_bound (y := y o) hw hh (by omega : 0 < a) ha'
      (show x o ≤ m+1 from rank_le ..)).2
    rw [Nat.cast_add m 1,Nat.cast_one] at hb
    exact hg' (hb (hs o ho hlt))

/-- The one-order domination inequality, using the recursive density
of the increasing test on the enlarged rank. -/
theorem domination (hh : 0 < h) (ha : a+h ≤ m) (hl : Distinct m L)
    (hd : Down D) (hf : Favors m L D) (ht : Up T) (hg : Favors m L T)
    (hw : Weights m h W d) :
    0 ≤ slack (space m) (weight m L D W) (test m L T a) (density m L T (a+h)) := by
  induction m generalizing L D T W d a with
  | zero => omega
  | succ m ih =>
    by_cases he : a = 0
    · subst a
      apply sum_nonneg
      intro o _
      apply mul_nonneg (hw.positive _ (rank_le ..)).le
      rw [test,pref_zero]
      exact sub_nonneg.mpr (density_empty _ _ ht _ ha)
    by_cases hb : a+h = m+1
    · rw [hb,density_full]
      apply sum_nonneg
      intro o ho
      apply mul_nonneg (hw.positive _ (rank_le ..)).le
      apply sub_nonneg.mpr
      rw [← pref_full _ _ o ho]
      exact hit_le (ht _ _ (pref_mono o ho (by omega) le_rfl))
    have ha' : a+h < m+1 := by omega
    apply (domination_step hh he ha' hl hd hf ht hg hw ?_).1
    intro D' T' i hi hd' hf' ht' hg'
    exact ih hi hl.rest' hd' hf' ht' hg' hw.inherit

end CrossUniform.Orders

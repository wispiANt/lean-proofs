module

public import LargeN.Interfaces
public import LargeN.Bern

@[expose] public section

open Finset
open scoped Classical

namespace LargeN

variable {V : Type}

/-! ## Changing a partition -/

/-- Recolouring the vertices of `D` changes at most `2 |D| |S|` defects. -/
lemma sample_defects_change (adj : V → V → Prop) (S : Finset V) (c c' : V → Fin 3) :
    #(defects adj S c') ≤ #(defects adj S c) + 2 * #{v ∈ S | c' v ≠ c v} * #S := by
  set D := {v ∈ S | c' v ≠ c v} with hD
  have h : defects adj S c' ⊆ defects adj S c ∪ (D ×ˢ S ∪ S ×ˢ D) := by
    rintro ⟨x, y⟩ h
    simp only [defects, mem_filter, mem_product, mem_union, hD] at h ⊢
    by_cases hx : c' x = c x
    · by_cases hy : c' y = c y
      · left; rw [← hx, ← hy]; exact h
      · right; right; exact ⟨h.1.1, h.1.2, hy⟩
    · right; left; exact ⟨⟨h.1.1, hx⟩, h.1.2⟩
  calc _ ≤ _ := card_le_card h
    _ ≤ #(defects adj S c) + (#(D ×ˢ S) + #(S ×ˢ D)) :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    _ = _ := by rw [card_product, card_product]; ring

/-- Class sizes add up. -/
lemma sample_class_sum (S : Finset V) (c : V → Fin 3) :
    #{v ∈ S | c v = 0} + #{v ∈ S | c v = 1} + #{v ∈ S | c v = 2} = #S := by
  have := card_eq_sum_card_fiberwise (f := c) (s := S) (t := univ) (fun _ _ => by simp)
  rw [this, Fin.sum_univ_three]

/-- Moving one vertex. -/
lemma sample_move (S : Finset V) (c : V → Fin 3) {v : V} (hv : v ∈ S) {j : Fin 3}
    (hj : c v ≠ j) :
    #{u ∈ S | Function.update c v j u = c v} + 1 = #{u ∈ S | c u = c v} ∧
    #{u ∈ S | Function.update c v j u = j} = #{u ∈ S | c u = j} + 1 ∧
    ∀ k, k ≠ c v → k ≠ j → #{u ∈ S | Function.update c v j u = k} = #{u ∈ S | c u = k} := by
  refine ⟨?_, ?_, fun k h1 h2 => ?_⟩
  · have : {u ∈ S | Function.update c v j u = c v} = {u ∈ S | c u = c v}.erase v := by
      ext u; by_cases h : u = v
      · subst h; simp [hj.symm]
      · simp [h]
    rw [this]; exact card_erase_add_one (by simp [hv])
  · have : {u ∈ S | Function.update c v j u = j} = insert v {u ∈ S | c u = j} := by
      ext u; by_cases h : u = v
      · subst h; simp [hv]
      · simp [h]
    rw [this, card_insert_of_notMem (by simp [hj])]
  · congr 1; ext u; by_cases h : u = v
    · subst h; simp [h1.symm, h2.symm]
    · simp [h]

/-- The arithmetic of a balancing step. -/
lemma sample_step_arith {a b k a' b' n : ℤ} (h1 : a' + 1 = a) (h2 : b' = b + 1) (h : b + 2 ≤ a)
    (hk1 : b ≤ k) (hk2 : k ≤ a) (hs : a + b + k = n) :
    |3 * a' - n| + |3 * b' - n| + |3 * k - n| + 1 ≤ |3 * a - n| + |3 * b - n| + |3 * k - n| := by
  rw [abs_of_pos (by omega : 0 < 3 * a - n), abs_of_neg (by omega : 3 * b - n < 0)]
  rcases abs_cases (3 * a' - n) with ⟨e, _⟩ | ⟨e, _⟩ <;>
  rcases abs_cases (3 * b' - n) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> omega

/-- The third class. -/
lemma sample_third : ∀ a b : Fin 3, a ≠ b →
    ∃ k, k ≠ a ∧ k ≠ b ∧ (univ : Finset (Fin 3)) = {a, b, k} := by decide

/-- One balancing step. -/
lemma sample_step (S : Finset V) (c : V → Fin 3) (h : ¬ Balanced S c) :
    ∃ v ∈ S, ∃ j, ∑ i, |3 * (#{u ∈ S | Function.update c v j u = i} : ℤ) - #S| + 1 ≤
      ∑ i, |3 * (#{u ∈ S | c u = i} : ℤ) - #S| := by
  obtain ⟨a, -, ha⟩ := exists_max_image univ (fun i => #{u ∈ S | c u = i}) univ_nonempty
  obtain ⟨b, -, hb⟩ := exists_min_image univ (fun i => #{u ∈ S | c u = i}) univ_nonempty
  replace ha : ∀ i, #{u ∈ S | c u = i} ≤ #{u ∈ S | c u = a} := fun i => ha i (mem_univ _)
  replace hb : ∀ i, #{u ∈ S | c u = b} ≤ #{u ∈ S | c u = i} := fun i => hb i (mem_univ _)
  have hab : #{u ∈ S | c u = b} + 2 ≤ #{u ∈ S | c u = a} := by
    by_contra hc
    refine h fun i j => ?_
    have := ha i; have := hb j; omega
  obtain ⟨v, hv⟩ : {u ∈ S | c u = a}.Nonempty := card_pos.1 (by omega)
  obtain ⟨hvS, rfl⟩ := mem_filter.1 hv
  have hne : c v ≠ b := by rintro rfl; omega
  obtain ⟨h1, h2, h3⟩ := sample_move S c hvS hne
  refine ⟨v, hvS, b, ?_⟩
  have hs := sample_class_sum S c
  obtain ⟨k, hk1, hk2, hk⟩ := sample_third (c v) b hne
  have e : ∀ F : Fin 3 → ℤ, ∑ i, F i = F (c v) + F b + F k := fun F => by
    rw [hk, sum_insert (by simp [hne, hk1.symm]), sum_insert (by simp [hk2.symm]), sum_singleton,
      add_assoc]
  have e' : #{u ∈ S | c u = c v} + #{u ∈ S | c u = b} + #{u ∈ S | c u = k} = #S := by
    have := e fun i => (#{u ∈ S | c u = i} : ℤ)
    rw [Fin.sum_univ_three] at this; omega
  have := ha k; have := hb k
  rw [e, e, h3 k hk1 hk2]
  exact sample_step_arith (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- A partition can be balanced at a cost controlled by the deviations of the class sizes. -/
lemma sample_balance (S : Finset V) : ∀ (k : ℕ) (c : V → Fin 3),
    ∑ i, |3 * (#{u ∈ S | c u = i} : ℤ) - #S| ≤ k →
    ∃ c', Balanced S c' ∧ #{v ∈ S | c' v ≠ c v} ≤ k := by
  intro k
  induction k with
  | zero =>
    intro c h
    by_cases hb : Balanced S c
    · exact ⟨c, hb, by simp⟩
    · obtain ⟨v, -, j, h'⟩ := sample_step S c hb
      have : 0 ≤ ∑ i, |3 * (#{u ∈ S | Function.update c v j u = i} : ℤ) - #S| :=
        sum_nonneg fun _ _ => abs_nonneg _
      push_cast at h; omega
  | succ k ih =>
    intro c h
    by_cases hb : Balanced S c
    · exact ⟨c, hb, by simp⟩
    · obtain ⟨v, -, j, h'⟩ := sample_step S c hb
      obtain ⟨c', h1, h2⟩ := ih (Function.update c v j) (by push_cast at h; omega)
      refine ⟨c', h1, ?_⟩
      have : {u ∈ S | c' u ≠ c u} ⊆ insert v {u ∈ S | c' u ≠ Function.update c v j u} := by
        intro u hu
        by_cases e : u = v
        · simp [e]
        · simpa [e] using hu
      exact (card_le_card this).trans ((card_insert_le _ _).trans (by omega))

/-- Part 1: in a tournament far from a blow-up a partition is unbalanced or has many defects. -/
lemma sample_far {adj : V → V → Prop} {S : Finset V} {δ γ : ℝ} (hγ : 40 * γ = δ)
    (hδ : 0 < δ) (hS : ¬ DistLT adj S (δ * #S ^ 2)) (c : V → Fin 3)
    (hc : ∀ i, |(#{v ∈ S | c v = i} : ℝ) - #S / 3| ≤ γ * #S) :
    δ / 2 * #S ^ 2 ≤ #(defects adj S c) := by
  set Z := ∑ i, |3 * (#{u ∈ S | c u = i} : ℤ) - #S| with hZ
  have hZ0 : 0 ≤ Z := sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨c', h1, h2⟩ := sample_balance S Z.toNat c (by omega)
  have h3 : (Z.toNat : ℝ) = Z := by exact_mod_cast Int.toNat_of_nonneg hZ0
  have h4 : (Z : ℝ) ≤ 9 * γ * #S := by
    rw [hZ]; push_cast
    calc _ ≤ ∑ _i : Fin 3, 3 * (γ * #S) := sum_le_sum fun i _ => by
          have := hc i
          rw [show (3 * (#{u ∈ S | c u = i} : ℝ) - #S) = 3 * (#{u ∈ S | c u = i} - #S / 3) by ring,
            abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
          linarith
      _ = _ := by simp; ring
  have h5 : δ * #S ^ 2 ≤ #(defects adj S c') := by
    by_contra h; exact hS ⟨c', h1, not_le.1 h⟩
  have h6 : (#(defects adj S c') : ℝ) ≤ #(defects adj S c) + 2 * #{v ∈ S | c' v ≠ c v} * #S := by
    exact_mod_cast sample_defects_change adj S c c'
  have h7 : (#{v ∈ S | c' v ≠ c v} : ℝ) ≤ 9 * γ * #S := by
    refine le_trans ?_ (h3 ▸ h4); exact_mod_cast h2
  have h8 := mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg (α := ℝ) #S)
  have h9 : 0 ≤ δ * (#S : ℝ) ^ 2 := by positivity
  subst hγ
  nlinarith

/-! ## Random tuples -/

/-- Second moment of a sum over a random tuple with centred entries. -/
lemma sample_second {α : Type} [Fintype α] (a : α → ℝ) (h0 : ∑ u, a u = 0) (h1 : ∀ u, |a u| ≤ 1) :
    ∀ q : ℕ, ∑ f : Fin q → α, (∑ i, a (f i)) ^ 2 ≤ q * (Fintype.card α : ℝ) ^ q := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    have h2 : ∑ u, a u ^ 2 ≤ Fintype.card α := by
      calc _ ≤ ∑ _u : α, (1 : ℝ) := sum_le_sum fun u _ => by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h1 u)
        _ = _ := by simp
    rw [← (Fin.consEquiv fun _ : Fin (q + 1) => α).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_sq,
      sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    simp only [← mul_sum, ← sum_mul, h0]
    push_cast
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (Fintype.card α : ℝ) ^ q)
    have h4 := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (Fintype.card α : ℝ))
    rw [pow_succ]; nlinarith

/-- Chebyshev for the number of entries of a random tuple in `X`. -/
lemma sample_cheb {α : Type} [Fintype α] [Nonempty α] (X : α → Prop) {q : ℕ} (hq : 0 < q) :
    (#{f : Fin q → α | (q : ℝ) / 12 ≤ |(#{i | X (f i)} : ℝ) - q * (#{u | X u} / Fintype.card α)|}
      : ℝ) ≤ 144 / q * (Fintype.card α : ℝ) ^ q := by
  set m : ℝ := (Fintype.card α : ℝ)
  have hm : 0 < m := by simp only [m]; exact_mod_cast Fintype.card_pos
  set x : ℝ := (#{u | X u} : ℝ)
  have hx0 : 0 ≤ x / m := by positivity
  have hx1 : x / m ≤ 1 := by
    rw [div_le_one hm]; simp only [x, m]; exact_mod_cast card_le_univ _
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have key := sample_second (fun u : α => (if X u then (1 : ℝ) else 0) - x / m)
    (by rw [sum_sub_distrib, sum_boole]; simp only [sum_const, card_univ, nsmul_eq_mul]
        change x - m * (x / m) = 0; field_simp; ring)
    (fun u => by rw [abs_le]; split_ifs <;> constructor <;> linarith) q
  have e : ∀ f : Fin q → α, ∑ i, ((if X (f i) then (1 : ℝ) else 0) - x / m) =
      (#{i | X (f i)} : ℝ) - q * (x / m) := fun f => by
    rw [sum_sub_distrib, sum_boole]; simp
  simp only [e] at key
  set F : Finset (Fin q → α) := {f | (q : ℝ) / 12 ≤ |(#{i | X (f i)} : ℝ) - q * (x / m)|}
  have h1 : #F * ((q : ℝ) / 12) ^ 2 ≤ q * m ^ q := by
    refine le_trans ?_ key
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun f hf => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ F) fun _ _ _ => sq_nonneg _)
    rw [← sq_abs ((#{i | X (f i)} : ℝ) - _)]
    exact pow_le_pow_left₀ (by positivity) (mem_filter.1 hf).2 2
  have h2 : (#F : ℝ) * q ≤ 144 * m ^ q := by
    refine le_of_mul_le_mul_right ?_ hq'
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hq']; exact h2

/-- Most tuples are injective. -/
lemma sample_inj {α : Type} [Fintype α] {q : ℕ} (hq : 0 < q) (h : 4 * q ^ 2 ≤ Fintype.card α) :
    (3 / 4 : ℝ) * (Fintype.card α : ℝ) ^ q ≤ #{f : Fin q → α | Function.Injective f} := by
  set m := Fintype.card α with hm
  have hqm : q ≤ m := by nlinarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hq.trans_le hqm
  have e : #{f : Fin q → α | Function.Injective f} = m.descFactorial q := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin]
  rw [e]
  have h1 : ((m - q : ℕ) : ℝ) ^ q ≤ m.descFactorial q := by
    exact_mod_cast (Nat.pow_le_pow_left (by omega) q).trans (Nat.pow_sub_le_descFactorial m q)
  refine le_trans ?_ h1
  rw [Nat.cast_sub hqm]
  have h4 : (4 : ℝ) * q ^ 2 ≤ m := by exact_mod_cast h
  have hle : (q : ℝ) / m ≤ 1 := by rw [div_le_one hm0]; exact_mod_cast hqm
  have h2 := one_add_mul_le_pow (a := -((q : ℝ) / m)) (by linarith) q
  have h3 : (q : ℝ) * (q / m) ≤ 1 / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hm0]; nlinarith
  calc _ ≤ (1 + -((q : ℝ) / m)) ^ q * (m : ℝ) ^ q :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; field_simp; ring

/-! ## Reconstructing a partition from a random tuple -/

/-- The error of `v` in class `i`, measured on the tuple `f` with classes `g`. -/
noncomputable def sampleErr (adj : V → V → Prop) {q : ℕ} (f : Fin q → V) (g : Fin q → Fin 3)
    (v : V) (i : Fin 3) : ℕ :=
  #{j | (g j = i + 1 ∧ adj (f j) v) ∨ (g j = i + 2 ∧ adj v (f j))}

/-- A class with the fewest errors. -/
noncomputable def samplePi (adj : V → V → Prop) {q : ℕ} (f : Fin q → V) (g : Fin q → Fin 3)
    (v : V) : Fin 3 :=
  (exists_min_image univ (sampleErr adj f g v) univ_nonempty).choose

lemma samplePi_eq {adj : V → V → Prop} {q : ℕ} {f : Fin q → V} {g : Fin q → Fin 3} {v : V}
    {i₀ : Fin 3} (h : ∀ i, i ≠ i₀ → sampleErr adj f g v i₀ < sampleErr adj f g v i) :
    samplePi adj f g v = i₀ := by
  by_contra hc
  have := (exists_min_image univ (sampleErr adj f g v) univ_nonempty).choose_spec.2 i₀ (mem_univ _)
  exact absurd (h _ hc) (not_lt.2 this)

/-- Counting in the subtype. -/
lemma sample_card_coe (U : Finset V) (P : V → Prop) : #{u : U | P u} = #{u ∈ U | P u} := by
  rw [← card_map (Function.Embedding.subtype _)]; congr 1; ext u; simp [and_comm]

/-- Each defect is seen at its two ends. -/
lemma sample_sum_defAt (adj : V → V → Prop) (U : Finset V) (c : V → Fin 3) :
    ∑ v ∈ U, defAt adj U c v ≤ 2 * #(defects adj U c) := by
  have h1 : #(defects adj U c) = ∑ v ∈ U, #{u ∈ U | c v = c u + 1 ∧ adj v u} := by
    simp only [defects, card_filter, sum_product]
  have h2 : #(defects adj U c) = ∑ v ∈ U, #{u ∈ U | c u = c v + 1 ∧ adj u v} := by
    simp only [defects, card_filter, sum_product]; exact sum_comm
  rw [two_mul]; nth_rw 1 [h1]; rw [h2, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [defAt, filter_or]; exact card_union_le _ _

lemma sample_fin3 : ∀ a b : Fin 3, (b = a + 2 ↔ a = b + 1) := by decide

/-- The errors of `v` on all of `U`: few in its own class, many in the others. -/
lemma sample_err_full {adj : V → V → Prop} (h : IsTour adj) {U : Finset V} {c : V → Fin 3}
    (hc : Balanced U c) (v : V) :
    err adj U c v (c v) = defAt adj U c v ∧
    ∀ i, i ≠ c v → #U ≤ 3 * (err adj U c v i + defAt adj U c v) + 2 := by
  constructor
  · unfold err defAt; congr 1; ext u
    simp only [mem_filter, sample_fin3 (c v) (c u)]; tauto
  · intro i hi
    have key : ∀ k, k ≠ c v → {u ∈ U | c u = k} ⊆ {u ∈ U | (c u = i + 1 ∧ adj u v) ∨
        (c u = i + 2 ∧ adj v u)} ∪ {u ∈ U | (c v = c u + 1 ∧ adj v u) ∨ (c u = c v + 1 ∧ adj u v)} →
        #U ≤ 3 * (err adj U c v i + defAt adj U c v) + 2 := by
      intro k _ hk
      have h1 := (card_le_card hk).trans (card_union_le _ _)
      have h2 := sample_class_sum U c
      have := hc 0 k; have := hc 1 k; have := hc 2 k
      have : #U ≤ 3 * #{u ∈ U | c u = k} + 2 := by
        have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
        rcases h3 k with rfl | rfl | rfl <;> omega
      unfold err defAt; omega
    have h3 : ∀ a i : Fin 3, i ≠ a → (i = a + 1 ∧ i + 1 ≠ a ∧ a = i + 1 + 1) ∨
        (i + 2 ≠ a ∧ i + 2 = a + 1) := by decide
    rcases h3 (c v) i hi with ⟨-, h4, h5⟩ | ⟨h4, h5⟩
    · refine key _ h4 fun u hu => ?_
      obtain ⟨hu, e⟩ := mem_filter.1 hu
      have hn : u ≠ v := by rintro rfl; exact h4 e.symm
      rw [mem_union, mem_filter, mem_filter]
      rcases h.total hn with a | a
      · exact Or.inl ⟨hu, Or.inl ⟨e, a⟩⟩
      · exact Or.inr ⟨hu, Or.inl ⟨by rw [e]; exact h5, a⟩⟩
    · refine key _ h4 fun u hu => ?_
      obtain ⟨hu, e⟩ := mem_filter.1 hu
      have hn : u ≠ v := by rintro rfl; exact h4 e.symm
      rw [mem_union, mem_filter, mem_filter]
      rcases h.total hn with a | a
      · exact Or.inr ⟨hu, Or.inr ⟨by rw [e]; exact h5, a⟩⟩
      · exact Or.inl ⟨hu, Or.inr ⟨e, a⟩⟩

/-- A vertex with few defects is rarely misplaced. -/
lemma sample_vertex {adj : V → V → Prop} (h : IsTour adj) {U : Finset V} {c : V → Fin 3}
    (hc : Balanced U c) (hU : 24 ≤ #U) {q : ℕ} (hq : 0 < q) {v : V}
    (hv : (defAt adj U c v : ℝ) < #U / 24) :
    (#{f : Fin q → U | samplePi adj (fun j => (f j : V)) (fun j => c (f j)) v ≠ c v} : ℝ) ≤
      432 / q * (#U : ℝ) ^ q := by
  have hne : Nonempty U := (card_pos.1 (by omega : 0 < #U)).to_subtype
  obtain ⟨X, hXd⟩ : ∃ X : Fin 3 → U → Prop, ∀ i u, X i u ↔
      ((c u = i + 1 ∧ adj u v) ∨ (c u = i + 2 ∧ adj v u)) := ⟨_, fun _ _ => Iff.rfl⟩
  let B : Fin 3 → Finset (Fin q → U) := fun i =>
    {f | (q : ℝ) / 12 ≤ |(#{j | X i (f j)} : ℝ) - q * (#{u | X i u} / Fintype.card U)|}
  have hB : ∀ i, (#(B i) : ℝ) ≤ 144 / q * (#U : ℝ) ^ q := fun i => by
    have := sample_cheb (X i) hq
    rw [Fintype.card_coe] at this; simpa only [B, Fintype.card_coe] using this
  have hX : ∀ i, #{u | X i u} = err adj U c v i := fun i => by
    have e : ({u | X i u} : Finset U) =
        ({u : U | (c u = i + 1 ∧ adj u v) ∨ (c u = i + 2 ∧ adj v u)} : Finset U) := by
      ext u; simp [hXd]
    rw [e]; unfold err
    convert sample_card_coe U fun u => (c u = i + 1 ∧ adj u v) ∨ (c u = i + 2 ∧ adj v u)
  have hE : ∀ (f : Fin q → U) i,
      sampleErr adj (fun j => (f j : V)) (fun j => c (f j)) v i = #{j | X i (f j)} := fun f i => by
    unfold sampleErr; congr 1; ext u; simp [hXd]
  have hs : ({f : Fin q → U | samplePi adj (fun j => (f j : V)) (fun j => c (f j)) v ≠ c v} :
      Finset (Fin q → U)) ⊆ univ.biUnion B := by
    intro f hf
    by_contra hn
    have hn' : ∀ i, |(#{j | X i (f j)} : ℝ) - q * (err adj U c v i / #U)| < q / 12 := by
      intro i
      by_contra hi
      refine hn (mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩)
      rw [hX, Fintype.card_coe]; exact not_lt.1 hi
    refine (mem_filter.1 hf).2 (samplePi_eq fun i hi => ?_)
    obtain ⟨h1, h2⟩ := sample_err_full h hc v
    have h3 := h2 i hi
    have hm : (24 : ℝ) ≤ #U := by exact_mod_cast hU
    have hm0 : (0 : ℝ) < #U := by linarith
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have h4 : (#U : ℝ) ≤ 3 * (err adj U c v i + defAt adj U c v) + 2 := by exact_mod_cast h3
    have h5 : (err adj U c v (c v) : ℝ) / #U ≤ 1 / 24 := by
      rw [h1, div_le_iff₀ hm0]; linarith
    have h6 : 1 / 4 ≤ (err adj U c v i : ℝ) / #U := by
      rw [le_div_iff₀ hm0]; linarith
    have h7 := (abs_lt.1 (hn' (c v))).2
    have h8 := (abs_lt.1 (hn' i)).1
    have h9 := mul_le_mul_of_nonneg_left h5 hq'.le
    have h10 := mul_le_mul_of_nonneg_left h6 hq'.le
    have : (#{j | X (c v) (f j)} : ℝ) < #{j | X i (f j)} := by linarith
    rw [hE, hE]; exact_mod_cast this
  calc _ ≤ (∑ i, #(B i) : ℝ) := by exact_mod_cast (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ _i : Fin 3, 144 / q * (#U : ℝ) ^ q := sum_le_sum fun i _ => hB i
    _ = _ := by simp; ring

/-- Misplaced vertices, summed over all tuples. -/
lemma sample_total {adj : V → V → Prop} (h : IsTour adj) {U : Finset V} {c : V → Fin 3}
    (hc : Balanced U c) (hU : 24 ≤ #U) {q : ℕ} {γ : ℝ} (hγ : 0 < γ) (hq : 27648 ≤ γ * q)
    (hd : (#(defects adj U c) : ℝ) ≤ γ / 3072 * #U ^ 2) :
    (∑ f : Fin q → U, #{v ∈ U | samplePi adj (fun j => (f j : V)) (fun j => c (f j)) v ≠ c v} : ℝ)
      ≤ γ / 32 * #U * (#U : ℝ) ^ q := by
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with e | e
    · subst e; norm_num at hq
    · exact e
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hm0 : (0 : ℝ) < #U := by exact_mod_cast (by omega : 0 < #U)
  set B := {v ∈ U | (#U : ℝ) / 24 ≤ defAt adj U c v} with hB
  have h1 : (#B : ℝ) * (#U / 24) ≤ 2 * #(defects adj U c) := by
    rw [← nsmul_eq_mul, ← sum_const]
    calc _ ≤ ∑ v ∈ B, (defAt adj U c v : ℝ) := sum_le_sum fun v hv => (mem_filter.1 hv).2
      _ ≤ ∑ v ∈ U, (defAt adj U c v : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
      _ ≤ _ := by exact_mod_cast sample_sum_defAt adj U c
  have h2 : (#B : ℝ) ≤ γ / 64 * #U := by
    refine le_of_mul_le_mul_right ?_ hm0
    nlinarith
  have h3 : 432 / (q : ℝ) ≤ γ / 64 := by rw [div_le_iff₀ hq']; linarith
  have hsw := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset (Fin q → U)))
    (t := U) fun f v => samplePi adj (fun j => (f j : V)) (fun j => c (f j)) v ≠ c v
  simp only [bipartiteAbove, bipartiteBelow] at hsw
  have hsw' := congrArg (Nat.cast (R := ℝ)) hsw
  push_cast at hsw'
  rw [hsw']
  have hP : (0 : ℝ) ≤ (#U : ℝ) ^ q := by positivity
  calc _ ≤ ∑ v ∈ U, ((if (#U : ℝ) / 24 ≤ defAt adj U c v then (#U : ℝ) ^ q else 0) +
        γ / 64 * (#U : ℝ) ^ q) := sum_le_sum fun v _ => by
          split_ifs with hv
          · refine le_add_of_le_of_nonneg ?_ (by positivity)
            refine (Nat.cast_le.2 (card_le_univ _)).trans ?_
            simp
          · rw [zero_add]
            exact (sample_vertex h hc hU hq0 (not_le.1 hv)).trans
              (mul_le_mul_of_nonneg_right h3 hP)
    _ = #B * (#U : ℝ) ^ q + #U * (γ / 64 * (#U : ℝ) ^ q) := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ γ / 64 * #U * (#U : ℝ) ^ q + #U * (γ / 64 * (#U : ℝ) ^ q) := by gcongr
    _ = _ := by ring

/-- Part 2: at least half of the tuples in `U` are injective and nearly recover `c`. -/
lemma sample_good {adj : V → V → Prop} (h : IsTour adj) {U : Finset V} {c : V → Fin 3}
    (hc : Balanced U c) (hU : 24 ≤ #U) {q : ℕ} {γ : ℝ} (hγ : 0 < γ) (hq : 27648 ≤ γ * q)
    (hqU : 4 * q ^ 2 ≤ #U) (hd : (#(defects adj U c) : ℝ) ≤ γ / 3072 * #U ^ 2) :
    (#U : ℝ) ^ q / 2 ≤ #{f ∈ Fintype.piFinset fun _ : Fin q => U | Function.Injective f ∧
      (#{v ∈ U | samplePi adj f (fun j => c (f j)) v ≠ c v} : ℝ) ≤ γ / 8 * #U} := by
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with e | e
    · subst e; norm_num at hq
    · exact e
  have hm0 : (0 : ℝ) < #U := by exact_mod_cast (by omega : 0 < #U)
  let w : (Fin q → U) → ℝ := fun f =>
    #{v ∈ U | samplePi adj (fun j => (f j : V)) (fun j => c (f j)) v ≠ c v}
  let I : Finset (Fin q → U) := {f | Function.Injective f}
  let B : Finset (Fin q → U) := {f | ¬ w f ≤ γ / 8 * #U}
  let G : Finset (Fin q → U) := {f | Function.Injective f ∧ w f ≤ γ / 8 * #U}
  have h1 : (#B : ℝ) * (γ / 8 * #U) ≤ γ / 32 * #U * (#U : ℝ) ^ q := by
    refine le_trans ?_ (sample_total h hc hU hγ hq hd)
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun f hf => (not_le.1 (mem_filter.1 hf).2).le).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun _ _ _ => Nat.cast_nonneg _)
  have h2 : (#B : ℝ) ≤ (#U : ℝ) ^ q / 4 := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < γ / 8 * #U)
    linarith
  have h3 : (3 / 4 : ℝ) * (#U : ℝ) ^ q ≤ #I := by
    have := sample_inj (α := U) hq0 (by rwa [Fintype.card_coe])
    rw [Fintype.card_coe] at this; convert this
  have h4 : (#I : ℝ) ≤ #G + #B := by
    have : I ⊆ G ∪ B := fun f hf => by
      by_cases e : w f ≤ γ / 8 * #U
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hf).2, e⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, e⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  have h5 : (#G : ℝ) ≤ #{f ∈ Fintype.piFinset fun _ : Fin q => U | Function.Injective f ∧
      (#{v ∈ U | samplePi adj f (fun j => c (f j)) v ≠ c v} : ℝ) ≤ γ / 8 * #U} := by
    refine Nat.cast_le.2 (card_le_card_of_injOn (fun f j => (f j : V)) (fun f hf => ?_)
      fun f _ f' _ e => ?_)
    · obtain ⟨-, a, b⟩ := mem_filter.1 hf
      exact mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => (f j).2,
        Subtype.val_injective.comp a, b⟩
    · funext j; exact Subtype.ext (congrFun e j)
  linarith

/-! ## The random subset -/

/-- `c` looks balanced with few defects on `W`, at scale `N`. -/
def SampleOK (adj : V → V → Prop) (δ N : ℝ) (c : V → Fin 3) (W : Finset V) : Prop :=
  (∀ i, |(#{v ∈ W | c v = i} : ℝ) - N / 3| ≤ δ / 80 * N) ∧
    (#(defects adj W c) : ℝ) ≤ δ / 4 * N ^ 2

/-- Removing `Q` destroys at most `2 |Q| |S|` defects. -/
lemma sample_defects_sdiff (adj : V → V → Prop) (S Q : Finset V) (c : V → Fin 3) :
    #(defects adj S c) ≤ #(defects adj (S \ Q) c) + 2 * #Q * #S := by
  have h : defects adj S c ⊆ defects adj (S \ Q) c ∪ (Q ×ˢ S ∪ S ×ˢ Q) := by
    rintro ⟨x, y⟩ h
    simp only [defects, mem_filter, mem_product, mem_union, mem_sdiff] at h ⊢
    tauto
  calc _ ≤ _ := card_le_card h
    _ ≤ #(defects adj (S \ Q) c) + (#(Q ×ˢ S) + #(S ×ˢ Q)) :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    _ = _ := by rw [card_product, card_product]; ring

/-- Removing `Q` from a class. -/
lemma sample_class_sdiff (S Q : Finset V) (c : V → Fin 3) (i : Fin 3) :
    #{v ∈ S \ Q | c v = i} ≤ #{v ∈ S | c v = i} ∧
    #{v ∈ S | c v = i} ≤ #{v ∈ S \ Q | c v = i} + #Q := by
  refine ⟨card_le_card (filter_subset_filter _ sdiff_subset),
    (card_le_card fun v hv => ?_).trans (card_union_le _ _)⟩
  simp only [mem_filter, mem_union, mem_sdiff] at hv ⊢
  tauto

/-- An unbalanced class is seen in the sample. -/
lemma sample_prob_class (hB : BernStmt) {adj : V → V → Prop} {S Q : Finset V} {p δ : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hN : 0 < p * #S) (hQ : (#Q : ℝ) ≤ δ / 160 * (p * #S))
    (c : V → Fin 3) {i : Fin 3} (hi : δ / 40 * #S < |(#{v ∈ S | c v = i} : ℝ) - #S / 3|) :
    bern p (S \ Q) (SampleOK adj δ (p * #S) c) ≤ 25600 / δ ^ 2 / (p * #S) := by
  set N := p * #S with hNd
  set C := {v ∈ S \ Q | c v = i} with hC
  have h1 := (hB V (S \ Q) p (δ / 160 * N) hp.le hp1 (by positivity)).1 C (filter_subset _ _)
  have h0 : (#(S \ Q) : ℝ) ≤ #S := by exact_mod_cast card_le_card sdiff_subset
  refine (bern_mono hp.le hp1 fun W hW h => ?_).trans (h1.trans ?_)
  · have e : C ∩ W = {v ∈ W | c v = i} := by
      ext v; simp only [hC, mem_inter, mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hW h.1, h.2⟩, h.1⟩⟩
    rw [e]
    obtain ⟨a, b⟩ := sample_class_sdiff S Q c i
    have a' : (#C : ℝ) ≤ #{v ∈ S | c v = i} := by exact_mod_cast a
    have b' : (#{v ∈ S | c v = i} : ℝ) ≤ #C + #Q := by exact_mod_cast b
    have a2 := mul_le_mul_of_nonneg_left a' hp.le
    have b2 := mul_le_mul_of_nonneg_left b' hp.le
    have hq : p * #Q ≤ #Q := mul_le_of_le_one_left (Nat.cast_nonneg _) hp1
    obtain ⟨h3, h4⟩ := abs_le.1 (h.1 i)
    rcases lt_abs.1 hi with h5 | h5
    · have h6 := mul_lt_mul_of_pos_left h5 hp
      refine le_trans ?_ (neg_le_abs _); linarith
    · have h6 := mul_lt_mul_of_pos_left h5 hp
      refine le_trans ?_ (le_abs_self _); linarith
  · calc _ ≤ N / (δ / 160 * N) ^ 2 := by
          gcongr; exact mul_le_mul_of_nonneg_left h0 hp.le
      _ = _ := by field_simp; norm_num

/-- Many defects are seen in the sample. -/
lemma sample_prob_defects (hB : BernStmt) {adj : V → V → Prop} {S Q : Finset V} {p δ : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hN : 1 ≤ p * #S) (hQ : (#Q : ℝ) ≤ δ / 160 * (p * #S))
    (c : V → Fin 3) (hi : δ / 2 * #S ^ 2 ≤ #(defects adj S c)) :
    bern p (S \ Q) (SampleOK adj δ (p * #S) c) ≤ 384 / δ ^ 2 / (p * #S) := by
  set N := p * #S with hNd
  have hN0 : 0 < N := by linarith
  have hsub : defects adj (S \ Q) c ⊆ (S \ Q).offDiag := by
    rintro ⟨x, y⟩ h
    obtain ⟨h1, h2, -⟩ := mem_filter.1 h
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    refine mem_offDiag.2 ⟨h3, h4, ?_⟩
    rintro (rfl : x = y)
    have : ∀ a : Fin 3, a ≠ a + 1 := by decide
    exact this _ h2
  have h1 := (hB V (S \ Q) p (δ / 8 * N ^ 2) hp.le hp1 (by positivity)).2 _ hsub
  have h0 : (#(S \ Q) : ℝ) ≤ #S := by exact_mod_cast card_le_card sdiff_subset
  refine (bern_mono hp.le hp1 fun W hW h => ?_).trans (h1.trans ?_)
  · have e : {q ∈ defects adj (S \ Q) c | q.1 ∈ W ∧ q.2 ∈ W} = defects adj W c := by
      ext ⟨x, y⟩; simp only [defects, mem_filter, mem_product]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨hW h.1.1, hW h.1.2⟩, h.2⟩, h.1⟩⟩
    rw [e]
    have h2 : (#(defects adj S c) : ℝ) ≤ #(defects adj (S \ Q) c) + 2 * #Q * #S := by
      exact_mod_cast sample_defects_sdiff adj S Q c
    have h3 := mul_le_mul_of_nonneg_left (hi.trans h2) (sq_nonneg p)
    have h4 : p ^ 2 * (δ / 2 * #S ^ 2) = δ / 2 * N ^ 2 := by rw [hNd]; ring
    have h5 : p ^ 2 * (2 * #Q * #S) ≤ δ / 80 * N ^ 2 := by
      calc p ^ 2 * (2 * #Q * #S) = 2 * (p * #Q) * N := by rw [hNd]; ring
        _ ≤ 2 * (δ / 160 * N) * N := by
          have := (mul_le_of_le_one_left (Nat.cast_nonneg #Q) hp1).trans hQ
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num)) hN0.le
        _ = _ := by ring
    have h6 := h.2
    have h7 : 0 ≤ δ * N ^ 2 := by positivity
    rw [mul_add] at h3
    refine le_trans ?_ (neg_le_abs _); linarith
  · calc _ ≤ (2 * p ^ 2 * #S ^ 2 + 4 * p ^ 3 * #S ^ 3) / (δ / 8 * N ^ 2) ^ 2 := by gcongr
      _ = (2 * N ^ 2 + 4 * N ^ 3) / (δ / 8 * N ^ 2) ^ 2 := by rw [hNd]; ring
      _ ≤ (6 * N ^ 3) / (δ / 8 * N ^ 2) ^ 2 := by
        gcongr
        have := mul_le_mul_of_nonneg_left hN (sq_nonneg N)
        nlinarith
      _ = _ := by field_simp; norm_num

/-- In a far tournament, a fixed partition rarely looks good on the sample. -/
lemma sample_prob (hB : BernStmt) {adj : V → V → Prop} {S Q : Finset V} {p δ : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hN : 1 ≤ p * #S) (hQ : (#Q : ℝ) ≤ δ / 160 * (p * #S))
    (hS : ¬ DistLT adj S (δ * #S ^ 2)) (c : V → Fin 3) :
    bern p (S \ Q) (SampleOK adj δ (p * #S) c) ≤ 25600 / δ ^ 2 / (p * #S) := by
  by_cases h : ∀ i, |(#{v ∈ S | c v = i} : ℝ) - #S / 3| ≤ δ / 40 * #S
  · refine (sample_prob_defects hB hp hp1 hδ hN hQ c
      (sample_far (by ring) hδ hS c h)).trans ?_
    gcongr; norm_num
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact sample_prob_class hB hp hp1 hδ (by linarith) hQ c hi

/-- Markov's inequality for the number of events that hold. -/
lemma sample_markov {ι : Type} (F : Finset ι) (G : ι → Finset V → Prop) {S : Finset V} {p t : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t) {E : Finset V → Prop}
    (h : ∀ U ⊆ S, E U → t ≤ #{f ∈ F | G f U}) :
    bern p S E ≤ (∑ f ∈ F, bern p S (G f)) / t := by
  refine (bern_mono hp hp1 h).trans ((bern_markov hp hp1 (f := fun U => (#{f ∈ F | G f U} : ℝ))
    (fun _ _ => Nat.cast_nonneg _) ht).trans (le_of_eq ?_))
  congr 1
  simp only [bern, sum_filter, card_filter, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => sum_congr rfl fun U _ => ?_
  split_ifs <;> simp

/-- The tuple `f` lies in `U` and predicts a good partition of the rest. -/
def SampleHit (adj : V → V → Prop) (δ N : ℝ) {q : ℕ} (f : Fin q → V) (U : Finset V) : Prop :=
  Function.Injective f ∧ ∃ g : Fin q → Fin 3, univ.image f ⊆ U ∧
    SampleOK adj δ N (samplePi adj f g) (U \ univ.image f)

/-- A tuple is rarely a hit. -/
lemma sample_hit_prob (hB : BernStmt) {adj : V → V → Prop} {S : Finset V} {p δ : ℝ} {q : ℕ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hN : 1 ≤ p * #S) (hQ : (q : ℝ) ≤ δ / 160 * (p * #S))
    (hS : ¬ DistLT adj S (δ * #S ^ 2)) {f : Fin q → V} (hf : ∀ j, f j ∈ S) :
    bern p S (SampleHit adj δ (p * #S) f) ≤ 3 ^ q * (p ^ q * (25600 / δ ^ 2 / (p * #S))) := by
  by_cases hi : Function.Injective f
  · have hc : #(univ.image f) = q := by rw [card_image_of_injective _ hi]; simp
    have hs : univ.image f ⊆ S := by
      intro v hv; obtain ⟨j, -, rfl⟩ := mem_image.1 hv; exact hf j
    refine (sample_markov (univ : Finset (Fin q → Fin 3)) (fun g U => univ.image f ⊆ U ∧
      SampleOK adj δ (p * #S) (samplePi adj f g) (U \ univ.image f)) hp.le hp1 one_pos
      fun U _ h => ?_).trans ?_
    · obtain ⟨-, g, hg⟩ := h
      refine Nat.one_le_cast.2 (card_pos.2 ⟨g, ?_⟩)
      simp only [mem_filter, mem_univ, true_and]; exact hg
    · rw [div_one]
      refine (sum_le_sum (g := fun _ => p ^ q * (25600 / δ ^ 2 / (p * #S))) fun g _ => ?_).trans
        (le_of_eq (by simp))
      rw [bern_superset hs, hc]
      exact mul_le_mul_of_nonneg_left (sample_prob hB hp hp1 hδ hN (by rwa [hc]) hS _)
        (by positivity)
  · have : bern p S (SampleHit adj δ (p * #S) f) = 0 := by
      unfold bern; rw [filter_false_of_mem fun U _ h => hi h.1, sum_empty]
    rw [this]; positivity

/-- A nearly recovered partition looks good at scale `N`. -/
lemma sample_transfer {adj : V → V → Prop} {U Q : Finset V} {c c' : V → Fin 3} {δ N : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hN : 0 < N) (hU : |(#U : ℝ) - N| < δ / 640 * N)
    (hQ : (#Q : ℝ) + 1 ≤ δ / 320 * N) (hc : Balanced U c)
    (hd : (#(defects adj U c) : ℝ) ≤ δ / 40 / 3072 * #U ^ 2)
    (hm : (#{v ∈ U | c' v ≠ c v} : ℝ) ≤ δ / 40 / 8 * #U) : SampleOK adj δ N c' (U \ Q) := by
  obtain ⟨u1, u2⟩ := abs_lt.1 hU
  have hδN : 0 < δ * N := by positivity
  have hδN1 : δ * N ≤ N := by nlinarith
  have hU2 : (#U : ℝ) ≤ 2 * N := by linarith
  have hm2 : δ * #U ≤ δ * (2 * N) := by gcongr
  constructor
  · intro i
    obtain ⟨a, b⟩ := sample_class_sdiff U Q c' i
    have h1 : #{v ∈ U | c' v = i} ≤ #{v ∈ U | c v = i} + #{v ∈ U | c' v ≠ c v} := by
      refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
      simp only [mem_filter, mem_union] at hv ⊢
      by_cases e : c' v = c v
      · left; exact ⟨hv.1, e ▸ hv.2⟩
      · right; exact ⟨hv.1, e⟩
    have h2 : #{v ∈ U | c v = i} ≤ #{v ∈ U | c' v = i} + #{v ∈ U | c' v ≠ c v} := by
      refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
      simp only [mem_filter, mem_union] at hv ⊢
      by_cases e : c' v = c v
      · left; exact ⟨hv.1, e.trans hv.2⟩
      · right; exact ⟨hv.1, e⟩
    have h3 : 3 * #{v ∈ U | c v = i} ≤ #U + 2 ∧ #U ≤ 3 * #{v ∈ U | c v = i} + 2 := by
      have := sample_class_sum U c
      have := hc 0 i; have := hc 1 i; have := hc 2 i
      have := hc i 0; have := hc i 1; have := hc i 2
      have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
      rcases h3 i with rfl | rfl | rfl <;> omega
    obtain ⟨h3, h4⟩ := h3
    rify at a b h1 h2 h3 h4
    rw [abs_le]; constructor <;> linarith
  · have h1 : (#(defects adj U c') : ℝ) ≤
        #(defects adj U c) + 2 * #{v ∈ U | c' v ≠ c v} * #U := by
      exact_mod_cast sample_defects_change adj U c c'
    have h2 : (#(defects adj (U \ Q) c') : ℝ) ≤ #(defects adj U c') := by
      refine Nat.cast_le.2 (card_le_card (filter_subset_filter _ ?_))
      exact product_subset_product sdiff_subset sdiff_subset
    have h3 := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) #U)
    have h4 : (#U : ℝ) ^ 2 ≤ (2 * N) ^ 2 := by gcongr
    have h5 := mul_le_mul_of_nonneg_left h4 hδ.le
    have h6 : 0 ≤ δ * (#U : ℝ) ^ 2 := by positivity
    nlinarith

/-- A sample close to a blow-up has many hits. -/
lemma sample_many_hits {adj : V → V → Prop} (h : IsTour adj) {S U : Finset V} (hUS : U ⊆ S)
    {δ N : ℝ} {q : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hq : 27648 ≤ δ / 40 * q)
    (hN : 48 ≤ N) (hN1 : 8 * (q : ℝ) ^ 2 ≤ N) (hQ : (q : ℝ) + 1 ≤ δ / 320 * N)
    (hU : |(#U : ℝ) - N| < δ / 640 * N) (hd : DistLT adj U (δ / 40 / 3072 * #U ^ 2)) :
    (N / 2) ^ q / 2 ≤ #{f ∈ Fintype.piFinset fun _ : Fin q => S | SampleHit adj δ N f U} := by
  obtain ⟨c, hc, hd⟩ := hd
  have hδN1 : δ * N ≤ N := by nlinarith
  have hU2 : N / 2 ≤ #U := by linarith [(abs_lt.1 hU).1]
  have h1 := sample_good h hc (by have : (24 : ℝ) ≤ #U := by linarith
                                  exact_mod_cast this) (by positivity : 0 < δ / 40) hq
    (by have : (4 : ℝ) * q ^ 2 ≤ #U := by linarith
        exact_mod_cast this) hd.le
  have h2 : (N / 2) ^ q ≤ (#U : ℝ) ^ q := pow_le_pow_left₀ (by linarith) hU2 q
  refine (by linarith : (N / 2) ^ q / 2 ≤ (#U : ℝ) ^ q / 2).trans (h1.trans ?_)
  refine Nat.cast_le.2 (card_le_card fun f hf => ?_)
  obtain ⟨hf, hi, hm⟩ := mem_filter.1 hf
  have hf := Fintype.mem_piFinset.1 hf
  have hs : univ.image f ⊆ U := by
    intro v hv; obtain ⟨j, -, rfl⟩ := mem_image.1 hv; exact hf j
  refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => hUS (hf j), hi, _, hs,
    sample_transfer hδ hδ1 (by linarith) hU ?_ hc hd.le hm⟩
  rw [card_image_of_injective _ hi]; simpa using hQ

/-- The bound for one tournament. -/
lemma sample_bound (hB : BernStmt) {adj : V → V → Prop} (h : IsTour adj) {S : Finset V}
    {p δ : ℝ} {q : ℕ} (hp : 0 < p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hq : 27648 ≤ δ / 40 * q) (hN : 48 ≤ p * #S) (hN1 : 8 * (q : ℝ) ^ 2 ≤ p * #S)
    (hQ : (q : ℝ) + 1 ≤ δ / 320 * (p * #S)) (hS : ¬ DistLT adj S (δ * #S ^ 2)) :
    bern p S (fun U => DistLT adj U (δ / 40 / 3072 * #U ^ 2)) ≤
      (409600 / δ ^ 2 + 2 * 6 ^ q * (25600 / δ ^ 2)) / (p * #S) := by
  set N := p * #S with hNd
  have hN0 : 0 < N := by linarith
  have h1 := (hB V S p (δ / 640 * N) hp.le hp1 (by positivity)).1 S subset_rfl
  have h2 := sample_markov (S := S) (p := p) (Fintype.piFinset fun _ : Fin q => S)
    (fun f => SampleHit adj δ N f) hp.le hp1 (by positivity : 0 < (N / 2) ^ q / 2)
    (E := fun U => |(#U : ℝ) - N| < δ / 640 * N ∧ DistLT adj U (δ / 40 / 3072 * #U ^ 2))
    fun U hU hE => sample_many_hits h hU hδ hδ1 hq hN hN1 hQ hE.1 hE.2
  have h3 : ∑ f ∈ Fintype.piFinset (fun _ : Fin q => S), bern p S (SampleHit adj δ N f) ≤
      3 ^ q * N ^ q * (25600 / δ ^ 2 / N) := by
    refine (sum_le_sum (g := fun _ => 3 ^ q * (p ^ q * (25600 / δ ^ 2 / N))) fun f hf =>
      sample_hit_prob hB hp hp1 hδ (by linarith) ?_ hS (Fintype.mem_piFinset.1 hf)).trans
        (le_of_eq ?_)
    · have : 0 ≤ δ * N := by positivity
      linarith
    · rw [sum_const, Fintype.card_piFinset_const, nsmul_eq_mul]; push_cast
      rw [hNd, mul_pow]; ring
  refine (bern_mono hp.le hp1 fun U hU hE => ?_).trans ((bern_or_le hp.le hp1 _ _).trans
    ((add_le_add h1 (h2.trans (div_le_div_of_nonneg_right h3 (by positivity)))).trans
      (le_of_eq ?_)))
  · rw [inter_eq_right.2 hU]
    by_cases a : |(#U : ℝ) - N| < δ / 640 * N
    · exact Or.inr ⟨a, hE⟩
    · exact Or.inl (not_lt.1 a)
  · have e : (6 : ℝ) ^ q = 3 ^ q * 2 ^ q := by rw [← mul_pow]; norm_num
    rw [← hNd, e, div_pow]; field_simp; norm_num

/-- Lemma 4.3, samples stay far. -/
theorem sample (hB : BernStmt) : SampleStmt := by
  intro δ hδ hδ1
  refine ⟨δ / 40 / 3072, by positivity, by linarith, fun κ hκ => ?_⟩
  obtain ⟨q, hq⟩ := exists_nat_ge (27648 / (δ / 40))
  rw [div_le_iff₀' (by positivity)] at hq
  set K := 409600 / δ ^ 2 + 2 * 6 ^ q * (25600 / δ ^ 2)
  refine ⟨48 + 8 * (q : ℝ) ^ 2 + (q + 1) / (δ / 320) + K / κ, fun V adj S p h hp hp1 hM hS => ?_⟩
  have a1 : 0 ≤ 8 * (q : ℝ) ^ 2 := by positivity
  have a2 : 0 ≤ (q + 1) / (δ / 320) := by positivity
  have a3 : 0 ≤ K / κ := by positivity
  refine (sample_bound hB h hp hp1 hδ hδ1 hq (by linarith) (by linarith) ?_ hS).trans ?_
  · rw [← div_le_iff₀' (by positivity)]; linarith
  · rw [div_le_iff₀ (by linarith), ← div_le_iff₀' hκ]; linarith

end LargeN

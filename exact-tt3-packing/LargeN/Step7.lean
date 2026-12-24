module

public import LargeN.CoverDefs

@[expose] public section

/-!
# Step 7: parity at `v`

Every star `S_{v,s}` loses at most one element, so that the two sizes at `v` are both even, or both
odd and `v` can use a cross triple.
-/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type} {adj : V → V → Prop}

/-- `v` is tight in `T[S]`, with `ε'' = ε² / 16`. -/
def S7Tight (adj : V → V → Prop) (S : Finset V) (ε : ℝ) (v : V) : Prop :=
  ε * #S ≤ #{u ∈ S | adj v u} ∧ ε * #S ≤ #{u ∈ S | adj u v} ∧
    (#{p ∈ {u ∈ S | adj u v} ×ˢ {u ∈ S | adj v u} | adj p.1 p.2} : ℝ) < ε ^ 2 / 16 * (#S : ℝ) ^ 2

/-- The first half of the proof of Lemma 4.2. -/
lemma step7_tight_step (h : IsTour adj) {S : Finset V} {ε : ℝ} (_hε : 0 < ε) (hS : 2 ≤ ε * #S)
    {v v' : V} (hv : S7Tight adj S ε v) (hv' : S7Tight adj S ε v') (hvv : adj v v') :
    ε / 4 * #S ≤ #{w ∈ {u ∈ S | adj u v} | adj w v'} := by
  by_contra! hc
  set m : ℝ := (#S : ℝ)
  set Y := {w ∈ {u ∈ S | adj u v} | adj v' w} with hY
  set Z := {w ∈ {u ∈ S | adj v u} | adj w v'} with hZ
  have asym : ∀ a b, adj a b → ¬ adj b a := fun a b hab =>
    (h.2 a b fun e => h.1 b (e ▸ hab)).1 hab
  -- `Y` is large
  have hYc : 3 / 4 * (ε * m) ≤ #Y := by
    have : #{u ∈ S | adj u v} ≤ #{w ∈ {u ∈ S | adj u v} | adj w v'} + #Y := by
      rw [← card_filter_add_card_filter_not (s := {u ∈ S | adj u v}) (fun w => adj w v')]
      refine Nat.add_le_add_left (card_le_card fun w hw => ?_) _
      obtain ⟨hw, hn⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨hw, (h.2 v' w fun e => asym _ _ hvv (e ▸ (mem_filter.1 hw).2)).2 hn⟩
    have h2 := hv.2.1
    have : (#{u ∈ S | adj u v} : ℝ) ≤ #{w ∈ {u ∈ S | adj u v} | adj w v'} + #Y := by
      exact_mod_cast this
    linarith
  -- every pair in `Y × Z` is an arc one way or the other
  have hYZ : #Y * #Z ≤ #{p ∈ {u ∈ S | adj u v} ×ˢ {u ∈ S | adj v u} | adj p.1 p.2} +
      #{p ∈ {u ∈ S | adj u v'} ×ˢ {u ∈ S | adj v' u} | adj p.1 p.2} := by
    rw [← card_product, ← card_filter_add_card_filter_not (s := Y ×ˢ Z) (fun p => adj p.1 p.2)]
    refine add_le_add (card_le_card fun p hp => ?_)
      (card_le_card_of_injOn Prod.swap (fun p hp => ?_) Prod.swap_injective.injOn)
    · simp only [hY, hZ, mem_filter, mem_product] at hp ⊢; tauto
    · simp only [hY, hZ, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      have hne : p.2 ≠ p.1 := fun e => asym _ _ hp.1.1.1.2 (e ▸ hp.1.2.1.2)
      have := (h.2 p.2 p.1 hne).2 hp.2
      tauto
  have hYZ' : (#Y : ℝ) * #Z ≤ ε ^ 2 / 8 * m ^ 2 := by
    have : (#Y : ℝ) * #Z ≤ #{p ∈ {u ∈ S | adj u v} ×ˢ {u ∈ S | adj v u} | adj p.1 p.2} +
      #{p ∈ {u ∈ S | adj u v'} ×ˢ {u ∈ S | adj v' u} | adj p.1 p.2} := by exact_mod_cast hYZ
    linarith [hv.2.2, hv'.2.2]
  have hZc : (#Z : ℝ) ≤ 1 / 6 * (ε * m) := by
    by_contra! hlt
    have : 3 / 4 * (ε * m) * (1 / 6 * (ε * m)) < #Y * #Z :=
      mul_lt_mul' hYc hlt (by positivity) (by linarith)
    nlinarith
  -- so the in-degree of `v'` is too small
  have hsub : {u ∈ S | adj u v'} ⊆ insert v ({w ∈ {u ∈ S | adj u v} | adj w v'} ∪ Z) := by
    intro u hu
    simp only [hZ, mem_insert, mem_union, mem_filter] at hu ⊢
    by_cases huv : u = v
    · exact Or.inl huv
    · have := h.2 u v huv; tauto
  have hin : #{u ∈ S | adj u v'} ≤ #{w ∈ {u ∈ S | adj u v} | adj w v'} + #Z + 1 :=
    (card_le_card hsub).trans ((card_insert_le _ _).trans (by gcongr; exact card_union_le _ _))
  have hin' : (#{u ∈ S | adj u v'} : ℝ) ≤ #{w ∈ {u ∈ S | adj u v} | adj w v'} + #Z + 1 := by
    exact_mod_cast hin
  linarith [hv'.2.1]

/-- Lemma 4.2, with `2√ε'' = ε / 2`. -/
theorem step7_card_tight_le (h : IsTour adj) (S : Finset V) {ε : ℝ} (hε : 0 < ε) (hS : 2 ≤ ε * #S) :
    (#{v ∈ S | S7Tight adj S ε v} : ℝ) ≤ ε / 2 * #S + 1 := by
  set A := {v ∈ S | S7Tight adj S ε v} with hA
  set m : ℝ := (#S : ℝ) with hm
  have hm0 : 0 < m := by by_contra! hc; nlinarith
  -- a tight vertex has few tight out-neighbours
  have few : ∀ v ∈ A, (#{u ∈ A | adj v u} : ℝ) ≤ ε / 4 * m := by
    intro v hv
    have hvt := (mem_filter.1 hv).2
    set B := {u ∈ A | adj v u} with hB
    have hsum : ∑ u ∈ B, #{w ∈ {u ∈ S | adj u v} | adj w u} ≤
        #{p ∈ {u ∈ S | adj u v} ×ˢ {u ∈ S | adj v u} | adj p.1 p.2} := by
      rw [← card_sigma]
      refine card_le_card_of_injOn (fun x => (x.2, x.1)) (fun x hx => ?_) ?_
      · simp only [hB, hA, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_product] at hx ⊢
        tauto
      · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ hxy
        simp only [Prod.mk.injEq] at hxy
        rw [hxy.1, hxy.2]
    have hlow : (#B : ℝ) * (ε / 4 * m) ≤ ∑ u ∈ B, (#{w ∈ {u ∈ S | adj u v} | adj w u} : ℝ) := by
      rw [← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun u hu => ?_
      have hu' := mem_filter.1 hu
      exact step7_tight_step h hε hS hvt (mem_filter.1 hu'.1).2 hu'.2
    have hsum' : ∑ u ∈ B, (#{w ∈ {u ∈ S | adj u v} | adj w u} : ℝ) ≤
        #{p ∈ {u ∈ S | adj u v} ×ˢ {u ∈ S | adj v u} | adj p.1 p.2} := by exact_mod_cast hsum
    by_contra! hlt
    have : ε / 4 * m * (ε / 4 * m) < #B * (ε / 4 * m) :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    nlinarith [hvt.2.2]
  have h1 := h.two_mul_sum_out A
  rcases Nat.eq_zero_or_pos #A with h0 | h0
  · rw [h0]; push_cast; positivity
  have h1' : 2 * ∑ v ∈ A, (#{u ∈ A | adj v u} : ℝ) = #A * (#A - 1) := by
    have : ((2 * ∑ v ∈ A, #{u ∈ A | adj v u} : ℕ) : ℝ) = ((#A * (#A - 1) : ℕ) : ℝ) := by rw [h1]
    push_cast [Nat.cast_sub h0] at this
    exact this
  have h2 : ∑ v ∈ A, (#{u ∈ A | adj v u} : ℝ) ≤ #A * (ε / 4 * m) := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ few
  have h3 : (0 : ℝ) < #A := by exact_mod_cast h0
  have : (#A : ℝ) * (#A - 1) ≤ #A * (ε / 2 * m) := by linarith
  linarith [le_of_mul_le_mul_left this h3]

/-- A packing covers an even number of pairs at `v`. -/
lemma step7_even_cov (h : IsTour adj) {U : Finset V} {D : Finset (Finset V)}
    (hD : IsPack adj U D) (v : V) : Even #{u ∈ U | Cov D v u} := by
  have e : {u ∈ U | Cov D v u} = {T ∈ D | v ∈ T}.biUnion fun T => T.erase v := by
    ext u
    simp only [mem_filter, mem_biUnion, mem_erase]
    constructor
    · rintro ⟨-, n, T, hT, a, b⟩; exact ⟨T, ⟨hT, a⟩, n.symm, b⟩
    · rintro ⟨T, ⟨hT, a⟩, n, b⟩; exact ⟨(hD.1 T hT).1 b, n.symm, T, hT, a, b⟩
  rw [e, card_biUnion]
  · refine even_sum _ fun T hT => ?_
    obtain ⟨hT, a⟩ := mem_filter.1 hT
    rw [card_erase_of_mem a, h.card_tr (hD.1 T hT).2]
    exact even_two
  · intro T hT T' hT' n
    obtain ⟨hT, a⟩ := mem_filter.1 hT
    obtain ⟨hT', a'⟩ := mem_filter.1 hT'
    refine disjoint_left.2 fun u b b' => ?_
    rw [mem_erase] at b b'
    exact absurd (hD.2 T hT T' hT' n) (not_le.2 (one_lt_card.2
      ⟨v, mem_inter.2 ⟨a, a'⟩, u, mem_inter.2 ⟨b.2, b'.2⟩, b.1.symm⟩))

/-- The two stars at `v` have even total size if `deg_G v` is even and `v` has no small star. -/
lemma step7_even_sum {U W : Finset V} {H G R : V → V → Prop} {τ C : ℝ} {k₀ : ℕ}
    {M M₁ : Finset (Finset V)} (h : IsTour adj) (hWU : W ⊆ U) (hG : GOK U H G k₀)
    (hM : MOK adj U W G R C M) (hM₁ : M1OK adj U W G R τ M M₁) {v : V} (hv : v ∈ U \ W)
    (hd : ∀ s, τ ≤ #(nb adj U s v)) (he : Even #{u ∈ U | G v u}) :
    Even (#(SS adj U W G τ M M₁ v true) + #(SS adj U W G τ M M₁ v false)) := by
  have e1 := card_filter_add_card_filter_not (s := {u ∈ U | G v u}) (fun u => Cov M v u)
  have e2 := card_filter_add_card_filter_not
    (s := {u ∈ {u ∈ U | G v u} | ¬ Cov M v u}) (fun u => Cov M₁ v u)
  have e3 := card_filter_add_card_filter_not
    (s := {u ∈ {u ∈ {u ∈ U | G v u} | ¬ Cov M v u} | ¬ Cov M₁ v u}) (fun u => adj v u)
  have a1 : {u ∈ {u ∈ U | G v u} | Cov M v u} = {u ∈ U | Cov M v u} := by
    ext u; simp only [mem_filter]
    exact ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, (hM.cov _ _ a.2).1⟩, a.2⟩⟩
  have a2 : {u ∈ {u ∈ {u ∈ U | G v u} | ¬ Cov M v u} | Cov M₁ v u} = {u ∈ U | Cov M₁ v u} := by
    ext u; simp only [mem_filter]
    exact ⟨fun a => ⟨a.1.1.1, a.2⟩,
      fun a => ⟨⟨⟨a.1, (hM₁.cov _ _ a.2).1⟩, (hM₁.cov _ _ a.2).2.1⟩, a.2⟩⟩
  have hW : ∀ u ∈ U, G v u → ¬ Cov M v u → ¬ Cov M₁ v u → u ∈ W := by
    intro u hu g c c'
    by_contra hw
    have hu' : u ∈ U \ W := mem_sdiff.2 ⟨hu, hw⟩
    rcases h.total (hG.sub _ _ g).2.2.1 with a | a
    · rcases hM₁.all v hv u hu' a g c with b | b
      · exact c' b
      · exact absurd (hd true) (not_le.2 b.1)
    · rcases hM₁.all u hu' v hv a (hG.symm _ _ g) (fun x => c x.symm) with b | b
      · exact c' b.symm
      · exact absurd (hd false) (not_le.2 b.2)
  have a3 : {u ∈ {u ∈ {u ∈ {u ∈ U | G v u} | ¬ Cov M v u} | ¬ Cov M₁ v u} | adj v u} =
      SS adj U W G τ M M₁ v true := by
    rw [SS, if_pos (hd true)]; ext u; simp only [nb, if_true, mem_filter]
    exact ⟨fun ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ => ⟨⟨hW u a b c d, e⟩, b, c, d⟩,
      fun ⟨⟨a, e⟩, b, c, d⟩ => ⟨⟨⟨⟨hWU a, b⟩, c⟩, d⟩, e⟩⟩
  have a4 : {u ∈ {u ∈ {u ∈ {u ∈ U | G v u} | ¬ Cov M v u} | ¬ Cov M₁ v u} | ¬ adj v u} =
      SS adj U W G τ M M₁ v false := by
    rw [SS, if_pos (hd false)]; ext u; simp only [nb, Bool.false_eq_true, if_false, mem_filter]
    exact ⟨fun ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ => ⟨⟨hW u a b c d, h.of_not (hG.sub _ _ b).2.2.1 e⟩, b, c, d⟩,
      fun ⟨⟨a, e⟩, b, c, d⟩ => ⟨⟨⟨⟨hWU a, b⟩, c⟩, d⟩, h.asymm e⟩⟩
  rw [a1] at e1
  rw [a2] at e2
  rw [a3, a4] at e3
  have c1 := step7_even_cov h hM.pack v
  have c2 := step7_even_cov h hM₁.pack v
  rw [Nat.even_iff] at *
  omega

/-- Drop one element if the size is odd. -/
def step7Drop (S : Finset V) : Finset V :=
  if h : Odd #S then S.erase (card_pos.1 h.pos).choose else S

lemma step7Drop_sub (S : Finset V) : step7Drop S ⊆ S := by
  unfold step7Drop; split_ifs
  · exact erase_subset _ _
  · exact Subset.rfl

lemma step7Drop_even (S : Finset V) : Even #(step7Drop S) := by
  unfold step7Drop; split_ifs with h
  · rw [card_erase_of_mem (card_pos.1 h.pos).choose_spec]
    exact h.tsub_odd odd_one
  · exact Nat.not_odd_iff_even.1 h

lemma step7Drop_card (S : Finset V) : #(S \ step7Drop S) ≤ 1 := by
  rw [card_sdiff_of_subset (step7Drop_sub S)]
  unfold step7Drop; split_ifs with h
  · rw [card_erase_of_mem (card_pos.1 h.pos).choose_spec]; omega
  · simp

lemma step7Drop_of_even {S : Finset V} (h : Even #S) : step7Drop S = S := by
  unfold step7Drop; rw [dif_neg (Nat.not_odd_iff_even.2 h)]

/-- Lemma 4.1 with a real threshold. -/
lemma step7_small (h : IsTour adj) (U : Finset V) {t : ℝ} (ht : 0 ≤ t) (s : Bool) :
    (#{v ∈ U | (#(nb adj U s v) : ℝ) < t} : ℝ) ≤ 2 * t + 1 := by
  have a : #{v ∈ U | (#(nb adj U s v) : ℝ) < t} ≤ 2 * ⌊t⌋₊ + 1 := by
    cases s
    · refine (card_le_card fun v hv => ?_).trans (small_in h U ⌊t⌋₊)
      rw [mem_filter] at hv ⊢
      exact ⟨hv.1, Nat.le_floor (by simpa [nb] using hv.2.le)⟩
    · refine (card_le_card fun v hv => ?_).trans (small_out h U ⌊t⌋₊)
      rw [mem_filter] at hv ⊢
      exact ⟨hv.1, Nat.le_floor (by simpa [nb] using hv.2.le)⟩
  have b : (#{v ∈ U | (#(nb adj U s v) : ℝ) < t} : ℝ) ≤ 2 * ⌊t⌋₊ + 1 := by exact_mod_cast a
  linarith [Nat.floor_le ht]

/-- The vertices at which something may be dropped. -/
def step7Bad (adj : V → V → Prop) (U : Finset V) (G : V → V → Prop) (τ ε : ℝ) : Finset V :=
  {v ∈ U | Odd #{u ∈ U | G v u}} ∪ ({v ∈ U | (#(nb adj U true v) : ℝ) < τ} ∪
    ({v ∈ U | (#(nb adj U false v) : ℝ) < τ} ∪ ({v ∈ U | (#(nb adj U true v) : ℝ) < ε * #U} ∪
      ({v ∈ U | (#(nb adj U false v) : ℝ) < ε * #U} ∪ {v ∈ U | S7Tight adj U ε v}))))

lemma step7_card_bad (h : IsTour adj) {U : Finset V} {H G : V → V → Prop} {τ ε : ℝ} {k₀ : ℕ}
    (hG : GOK U H G k₀) (hτ : 0 ≤ τ) (hε : 0 < ε) (hU : 6 ≤ ε * #U) :
    (#(step7Bad adj U G τ ε) : ℝ) ≤ k₀ + 4 * τ + 2 + 5 * ε * #U := by
  have a : #(step7Bad adj U G τ ε) ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _)) _)) _)
  have a' := (Nat.cast_le (α := ℝ)).2 a
  push_cast at a'
  have b : (#{v ∈ U | Odd #{u ∈ U | G v u}} : ℝ) ≤ k₀ := by exact_mod_cast hG.odd
  have c1 := step7_small h U hτ true
  have c2 := step7_small h U hτ false
  have c3 := step7_small h U (t := ε * #U) (by linarith) true
  have c4 := step7_small h U (t := ε * #U) (by linarith) false
  have c5 := step7_card_tight_le h U hε (by linarith)
  linarith

/-- Step 7. -/
theorem step7 : Step7Stmt := by
  intro ε hε _
  refine ⟨⌈6 / ε⌉₊, ?_⟩
  intro V adj H G R U W τ C k₀ M M₁ h hm hτ hWU hG hM hM₁
  have hU : 6 ≤ ε * #U := by
    have := (div_le_iff₀ hε).1 (Nat.ceil_le.1 hm); linarith
  have hτ0 : 0 ≤ τ := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hτ.1
  set S := SS adj U W G τ M M₁ with hS
  let Q : V → Prop := fun v => Odd #(S v true) ∧ Odd #(S v false) ∧ CrossV adj U ε v
  let S' : V → Bool → Finset V := fun v s => if Q v then S v s else step7Drop (S v s)
  have pos : ∀ v s, Q v → S' v s = S v s := fun v s q => if_pos q
  have neg : ∀ v s, ¬ Q v → S' v s = step7Drop (S v s) := fun v s q => if_neg q
  have one : ∀ v s, #(S v s \ S' v s) ≤ 1 := by
    intro v s
    by_cases q : Q v
    · rw [pos v s q]; simp
    · rw [neg v s q]; exact step7Drop_card _
  refine ⟨S', fun v s => ?_, one, fun v _ => ?_, ?_⟩
  · by_cases q : Q v
    · rw [pos v s q]
    · rw [neg v s q]; exact step7Drop_sub _
  · by_cases q : Q v
    · rw [pos v _ q, pos v _ q]; exact Or.inr q
    · rw [neg v _ q, neg v _ q]; exact Or.inl ⟨step7Drop_even _, step7Drop_even _⟩
  have good : ∀ v ∈ U \ W, v ∉ step7Bad adj U G τ ε → ∀ s, S' v s = S v s := by
    intro v hv hb s
    have hvU := (mem_sdiff.1 hv).1
    simp only [step7Bad, mem_union, mem_filter, hvU, true_and, not_or, not_lt,
      Nat.not_odd_iff_even] at hb
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
    have ev := step7_even_sum h hWU hG hM hM₁ hv (fun s => by cases s <;> assumption) b1
    by_cases q : Q v
    · exact pos v s q
    · rw [neg v s q]
      refine step7Drop_of_even ?_
      have cr : CrossV adj U ε v := by
        refine ⟨b4, b5, ?_⟩
        by_contra! hc
        exact b6 ⟨by simpa [nb] using b4, by simpa [nb] using b5, by simpa [nb] using hc⟩
      have nq : ¬ (Odd #(S v true) ∧ Odd #(S v false)) := fun x => q ⟨x.1, x.2, cr⟩
      rw [← hS] at ev
      simp only [Nat.odd_iff, Nat.even_iff] at nq ev ⊢
      cases s <;> omega
  have key : ∑ v ∈ U \ W, ∑ s : Bool, #(S v s \ S' v s) ≤ 2 * #(step7Bad adj U G τ ε) := by
    calc _ ≤ ∑ v ∈ U \ W, (if v ∈ step7Bad adj U G τ ε then 2 else 0) := by
          refine sum_le_sum fun v hv => ?_
          rw [Fintype.sum_bool]
          split_ifs with b
          · exact Nat.add_le_add (one v true) (one v false)
          · rw [good v hv b, good v hv b]; simp
      _ = 2 * #{v ∈ U \ W | v ∈ step7Bad adj U G τ ε} := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card fun v hv => (mem_filter.1 hv).2)
  have key' := (Nat.cast_le (α := ℝ)).2 key
  push_cast at key'
  linarith [step7_card_bad h hG hτ0 hε hU]

end LargeN

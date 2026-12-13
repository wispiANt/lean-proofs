module

public import Alspach.BFMOne

@[expose] public section

/-!
# BFM, part 10: every connected 4-regular circulant `⟨{a, b}⟩_n` is two Hamilton cycles

* `exists_HD_odd`: every simple `Γ(2t+1, k, c)` (any `c`) has a Hamilton decomposition with
  property P. Induction on `t` by Lemma 1; bases `Γ(1, k, c)` (part 5 for `c` a unit, part 9
  otherwise), and at `t = 1` the non-simple reductions `c = 0` (`C₃ □ C_k`, part 8) and
  `2c = 0` (`Γ(3, 2h, h)`, part 8).
* `bfm_odd`: `⟨{a, b}⟩_n` with `gcd(a, n)` odd and `gcd(gcd(a, n), b) = 1` (part 5's map
  `(i, j) ↦ i b + j a` needs only this coprimality to be a bijection).
* `bfm` (**V Theorem 87 for circulants**): `1 ≤ a, b`, `a ≠ b`, `2a, 2b < n`,
  `gcd(a, b, n) = 1`. One of `gcd(a, n)`, `gcd(b, n)` is odd, since they are coprime.
-/

namespace Alspach
namespace BFM

theorem half_of_two (k : ℕ) [NeZero k] (c : ZMod k) (hc0 : c ≠ 0) (h2 : 2 * c = 0) :
    k = 2 * c.val := by
  have hv : c.val ≠ 0 := fun h => hc0 ((ZMod.val_eq_zero c).1 h)
  have hlt := ZMod.val_lt c
  have h' : ((2 * c.val : ℕ) : ZMod k) = ((0 : ℕ) : ZMod k) := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact h2
  rw [ZMod.natCast_eq_natCast_iff', Nat.zero_mod] at h'
  by_cases hle : k ≤ 2 * c.val
  · rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)] at h'
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h'
    omega

/-- Every simple `Γ(2t+1, k, c)` has a Hamilton decomposition with property P. -/
theorem exists_HD_odd (k : ℕ) [NeZero k] (hk : 3 ≤ k) (c : ZMod k) :
    ∀ t : ℕ, (t = 0 → c ≠ 1 ∧ c ≠ -1 ∧ 2 * c ≠ 0) → Nonempty (HD (2 * t + 1) k c) := by
  by_cases hu : IsUnit c
  · intro t ht
    exact exists_HD k hk c hu (2 * t + 1) (by omega)
      (fun h => ⟨(ht (by omega)).1, (ht (by omega)).2.1⟩)
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    rcases t with _ | _ | t
    · obtain ⟨_, _, h2c⟩ := ht rfl
      exact base1nu k c hu (fun h => h2c (by rw [h, mul_zero])) h2c
    · show Nonempty (HD 3 k c)
      by_cases hc0 : c = 0
      · subst hc0
        exact torusHD hk
      by_cases h2c : 2 * c = 0
      · obtain ⟨h, hh, hch⟩ : ∃ h : ℕ, k = 2 * h ∧ c = ((h : ℕ) : ZMod k) :=
          ⟨c.val, half_of_two k c hc0 h2c, (ZMod.natCast_zmod_val c).symm⟩
        subst hch
        subst hh
        haveI : NeZero h := ⟨by omega⟩
        exact halfHD (by omega)
      · obtain ⟨H⟩ := ih 0 (by omega) (fun _ => ⟨fun h => hu (by rw [h]; exact isUnit_one),
          fun h => hu (by rw [h]; exact isUnit_one.neg), h2c⟩)
        exact ⟨lemma1 H⟩
    · obtain ⟨H⟩ := ih (t + 1) (by omega) (fun h => absurd h (by omega))
      have e : 2 * (t + 1 + 1) + 1 = 2 * (t + 1) + 3 := by ring
      rw [e]
      exact ⟨lemma1 H⟩

end BFM

open BFM

theorem bfm_odd {n a b : ℕ} [NeZero n] (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    (ha2 : 2 * a < n) (hb2 : 2 * b < n) (hodd : Odd (Nat.gcd a n))
    (hcop : Nat.Coprime (Nat.gcd a n) b) :
    ∃ H1 H2 : List (ZMod n), IsDecomp (circulant n {a, b}) [H1, H2] ∧
      H1.length = n ∧ H2.length = n := by
  -- parameters `α = gcd(a, n)`, `n = α k`, `a = α a1`
  obtain ⟨α, hαdef⟩ : ∃ α, α = Nat.gcd a n := ⟨_, rfl⟩
  have hαpos : 0 < α := by rw [hαdef]; exact Nat.gcd_pos_of_pos_left _ (by omega)
  have hαa : α ∣ a := by rw [hαdef]; exact Nat.gcd_dvd_left a n
  have hαn : α ∣ n := by rw [hαdef]; exact Nat.gcd_dvd_right a n
  have hαle : α ≤ a := Nat.le_of_dvd (by omega) hαa
  obtain ⟨k, hk⟩ := hαn
  obtain ⟨a1, ha1⟩ := hαa
  have hk3 : 3 ≤ k := by
    by_contra h
    have : α * k ≤ α * 2 := Nat.mul_le_mul_left α (by omega)
    omega
  haveI : NeZero k := ⟨by omega⟩
  haveI : Fact (1 < k) := ⟨by omega⟩
  have hcopk : Nat.Coprime a1 k := by
    have h := Nat.coprime_div_gcd_div_gcd (m := a) (n := n) (by rw [← hαdef]; exact hαpos)
    rw [← hαdef, ha1, hk, Nat.mul_div_cancel_left _ hαpos, Nat.mul_div_cancel_left _ hαpos] at h
    exact h
  have hαb : Nat.Coprime α b := by rw [hαdef]; exact hcop
  obtain ⟨t, ht⟩ := hodd
  have hαt : α = 2 * t + 1 := by rw [hαdef]; exact ht
  -- `c = b / a1` in `ZMod k`
  have hinv : (a1 : ZMod k) * (a1 : ZMod k)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one a1 hcopk
  set c : ZMod k := (b : ZMod k) * (a1 : ZMod k)⁻¹ with hcdef
  have hca : c * (a1 : ZMod k) = b := by
    rw [hcdef]; linear_combination (b : ZMod k) * hinv
  have h1k := one_ne_zero' (k := k) (by omega)
  have h2k := two_ne_zero' hk3
  have hα1 : α = 1 → c ≠ 1 ∧ c ≠ -1 ∧ 2 * c ≠ 0 := by
    intro h1
    rw [h1] at ha1 hk
    have hak : a1 < k := by omega
    have hbk' : b < k := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro hc1
      rw [hc1, one_mul] at hca
      exact hab (by rw [ha1, one_mul]; exact eq_of_natCast_eq hak hbk' hca)
    · intro hcm
      rw [hcm] at hca
      have : ((a1 + b : ℕ) : ZMod k) = 0 := by push_cast; linear_combination -hca
      exact natCast_ne_zero_of_lt (by omega) (by omega) this
    · intro h2
      have : ((2 * b : ℕ) : ZMod k) = 0 := by
        push_cast; rw [← hca]; linear_combination (a1 : ZMod k) * h2
      exact natCast_ne_zero_of_lt (by omega) (by omega) this
  have hne : Nonempty (HD α k c) := by
    rw [hαt]
    exact exists_HD_odd k hk3 c t (fun h0 => hα1 (by omega))
  obtain ⟨H⟩ := hne
  have hs : Simple α k c := ⟨hαpos, hk3, hα1, fun h => absurd h (by omega)⟩
  -- the map `(i, j) ↦ i b + j a`
  have hn0 : ((n : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
  have hαk : (α : ZMod n) * (k : ZMod n) = 0 := by
    rw [← Nat.cast_mul, ← hk, hn0]
  have hacast : (a : ZMod n) = (α : ZMod n) * (a1 : ZMod n) := by rw [ha1, Nat.cast_mul]
  have hmodk : ∀ p : ℕ, (α : ZMod n) * ((p % k : ℕ) : ZMod n) = (α : ZMod n) * (p : ZMod n) := by
    intro p
    have e : (p : ZMod n) = ((k * (p / k) : ℕ) : ZMod n) + ((p % k : ℕ) : ZMod n) := by
      rw [← Nat.cast_add, Nat.div_add_mod]
    rw [e]
    simp only [Nat.cast_mul]
    linear_combination (-((p / k : ℕ) : ZMod n)) * hαk
  let g : ZMod k → ZMod n := fun x => ((x.val : ℕ) : ZMod n) * (a : ZMod n)
  have hg_add : ∀ x y : ZMod k, g (x + y) = g x + g y := by
    intro x y
    simp only [g]
    rw [ZMod.val_add, hacast]
    have := hmodk (x.val + y.val)
    simp only [Nat.cast_add] at this ⊢
    linear_combination (a1 : ZMod n) * this
  have hg_one : g 1 = a := by
    simp only [g]; rw [ZMod.val_one]; simp
  have hg_c : g c = (α : ZMod n) * b := by
    simp only [g]
    have h1 : ((c.val * a1 : ℕ) : ZMod k) = ((b : ℕ) : ZMod k) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact hca
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    have h2 := hmodk (c.val * a1)
    have h3 := hmodk b
    rw [h1] at h2
    rw [hacast]
    rw [Nat.cast_mul] at h2
    linear_combination -h2 + h3
  let f : Vx α k → ZMod n := fun v => ((v.1.val : ℕ) : ZMod n) * (b : ZMod n) + g v.2
  have hfA : ∀ v, f (A v) = f v + a := by
    intro v
    simp only [f, A]
    rw [hg_add, hg_one]; ring
  have hfB : ∀ v, f (B c v) = f v + b := by
    rintro ⟨⟨i, hi⟩, j⟩
    by_cases h : i + 1 < α
    · rw [B_lt' c i hi h]
      simp only [f]
      push_cast; ring
    · rw [B_last' c i hi (by omega)]
      simp only [f]
      rw [hg_add, hg_c]
      have hi1 : ((i : ℕ) : ZMod n) + 1 = (α : ZMod n) := by
        rw [show α = i + 1 by omega]; push_cast; ring
      simp only [Nat.cast_zero, zero_mul, zero_add]
      linear_combination (-(b : ZMod n)) * hi1
  have hfinj : Function.Injective f := by
    rintro ⟨⟨i, hi⟩, j⟩ ⟨⟨i', hi'⟩, j'⟩ h
    simp only [f, g] at h
    have h' : ((i * b + j.val * a : ℕ) : ZMod n) = ((i' * b + j'.val * a : ℕ) : ZMod n) := by
      simp only [Nat.cast_add, Nat.cast_mul]; exact h
    rw [ZMod.natCast_eq_natCast_iff] at h'
    have hmodα : i * b + j.val * a ≡ i' * b + j'.val * a [MOD α] :=
      Nat.ModEq.of_dvd (Dvd.intro k hk.symm) h'
    have e1 : ∀ (x : ℕ) (y : ZMod k), x * b + y.val * a = x * b + α * (y.val * a1) := by
      intro x y; rw [ha1]; ring
    rw [e1, e1] at hmodα
    have hib : i * b ≡ i' * b [MOD α] := by
      unfold Nat.ModEq at hmodα ⊢
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hmodα
    have hii : i ≡ i' [MOD α] := Nat.ModEq.cancel_right_of_coprime hαb hib
    have hii' : i = i' := by
      unfold Nat.ModEq at hii
      rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at hii
    subst hii'
    have hj : j.val * a ≡ j'.val * a [MOD n] := Nat.ModEq.add_left_cancel' _ h'
    rw [hk, ha1, show j.val * (α * a1) = α * (j.val * a1) by ring,
      show j'.val * (α * a1) = α * (j'.val * a1) by ring] at hj
    have hj2 : j.val * a1 ≡ j'.val * a1 [MOD k] := Nat.ModEq.mul_left_cancel' (by omega) hj
    have hj3 : j.val ≡ j'.val [MOD k] :=
      Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm hcopk) hj2
    have hj4 : j.val = j'.val := by
      unfold Nat.ModEq at hj3
      rwa [Nat.mod_eq_of_lt (ZMod.val_lt j), Nat.mod_eq_of_lt (ZMod.val_lt j')] at hj3
    rw [ZMod.val_injective k hj4]
  have hfbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, ZMod.card, hk]
  -- the two colour classes, as cycles of `Γ`, then of `⟨{a, b}⟩_n`
  obtain ⟨l1, hl1c, hl1len, hl1e⟩ := H.exists_cycle hs true
  obtain ⟨l2, hl2c, hl2len, hl2e⟩ := H.exists_cycle hs false
  have ha0 : (a : ZMod n) ≠ 0 := natCast_ne_zero_of_lt (by omega) (by omega)
  have hb0 : (b : ZMod n) ≠ 0 := natCast_ne_zero_of_lt (by omega) (by omega)
  have hsub : ∀ (l : List (Vx α k)) (bb : Bool),
      (∀ e, e ∈ cycleEdges l ↔ e ∈ Fb c H.cA H.cB bb) →
      ∀ e ∈ cycleEdges (l.map f), e ∈ circulant n {a, b} := by
    intro l bb hle e he
    rw [cycleEdges_map, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    have he0' := (hle e0).1 he0
    simp only [Fb, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at he0'
    rcases he0' with ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩
    · rw [Sym2.map_mk, hfA, mk_mem_circulant]
      refine ⟨fun h => ha0 (by linear_combination -h), a, by simp, Or.inl rfl⟩
    · rw [Sym2.map_mk, hfB, mk_mem_circulant]
      refine ⟨fun h => hb0 (by linear_combination -h), b, by simp, Or.inl rfl⟩
  refine ⟨l1.map f, l2.map f, ⟨⟨?_, ?_, ?_⟩, ?_⟩, by rw [List.length_map, hl1len, hk],
    by rw [List.length_map, hl2len, hk]⟩
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hl1c.map hfinj
    · exact hl2c.map hfinj
  · rw [edgesOf_cons, edgesOf_cons, edgesOf_nil, List.append_nil, cycleEdges_map, cycleEdges_map,
      List.nodup_append]
    refine ⟨List.Nodup.map (Sym2.map.injective hfinj) (nodup_cycleEdges hl1c),
      List.Nodup.map (Sym2.map.injective hfinj) (nodup_cycleEdges hl2c), ?_⟩
    intro x hx y hy hxy
    rw [List.mem_map] at hx hy
    obtain ⟨e1, he1, rfl⟩ := hx
    obtain ⟨e2, he2, rfl⟩ := hy
    have := Sym2.map.injective hfinj hxy
    subst this
    exact Fb_disj hs H.cA H.cB ((hl1e e1).1 he1) ((hl2e e1).1 he2)
  · intro e he
    rw [edgesOf_cons, edgesOf_cons, edgesOf_nil, List.append_nil, List.mem_append] at he
    rcases he with he | he
    · exact hsub l1 true hl1e e he
    · exact hsub l2 false hl2e e he
  · intro e he
    obtain ⟨_, x, s, hs', rfl⟩ := mem_circulant.1 he
    obtain ⟨v, rfl⟩ := hfbij.2 x
    have hmem : ∀ e0 : Sym2 (Vx α k), (e0 ∈ Fb c H.cA H.cB true ∨ e0 ∈ Fb c H.cA H.cB false) →
        Sym2.map f e0 ∈ edgesOf [l1.map f, l2.map f] := by
      intro e0 h0
      rw [edgesOf_cons, edgesOf_cons, edgesOf_nil, List.append_nil, List.mem_append,
        cycleEdges_map, cycleEdges_map]
      rcases h0 with h0 | h0
      · exact Or.inl (List.mem_map_of_mem ((hl1e e0).2 h0))
      · exact Or.inr (List.mem_map_of_mem ((hl2e e0).2 h0))
    have hcol : ∀ (bb : Bool) (e0 : Sym2 (Vx α k)), e0 ∈ Fb c H.cA H.cB bb →
        e0 ∈ Fb c H.cA H.cB true ∨ e0 ∈ Fb c H.cA H.cB false := by
      intro bb e0 h0; cases bb
      · exact Or.inr h0
      · exact Or.inl h0
    rw [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl
    · have := hmem _ (hcol _ _ (A_mem_Fb (c := c) (cA := H.cA) (cB := H.cB) v))
      rwa [Sym2.map_mk, hfA] at this
    · have := hmem _ (hcol _ _ (B_mem_Fb (c := c) (cA := H.cA) (cB := H.cB) v))
      rwa [Sym2.map_mk, hfB] at this

/-- **BFM for circulants (V Theorem 87 as V uses it).** For `1 ≤ a, b`, `a ≠ b`, `2a, 2b < n`
and `gcd(a, b, n) = 1` (connected), the 4-regular circulant `⟨{a, b}⟩_n` decomposes into two
Hamilton cycles. -/
theorem bfm {n a b : ℕ} [NeZero n] (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    (ha2 : 2 * a < n) (hb2 : 2 * b < n) (hconn : Nat.gcd (Nat.gcd a b) n = 1) :
    ∃ H1 H2 : List (ZMod n), IsDecomp (circulant n {a, b}) [H1, H2] ∧
      H1.length = n ∧ H2.length = n := by
  have hd : ∀ d, d ∣ a → d ∣ b → d ∣ n → d = 1 := by
    intro d h1 h2 h3
    have := Nat.dvd_gcd (Nat.dvd_gcd h1 h2) h3
    rw [hconn] at this
    exact Nat.dvd_one.1 this
  have hca : Nat.Coprime (Nat.gcd a n) b := by
    unfold Nat.Coprime
    exact hd _ ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  have hcb : Nat.Coprime (Nat.gcd b n) a := by
    unfold Nat.Coprime
    exact hd _ (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  rcases Nat.even_or_odd (Nat.gcd a n) with he | ho
  · have hob : Odd (Nat.gcd b n) := by
      rcases Nat.even_or_odd (Nat.gcd b n) with he' | ho'
      · exfalso
        have h2a := even_iff_two_dvd.1 he
        have h2b := even_iff_two_dvd.1 he'
        have := hd 2 (h2a.trans (Nat.gcd_dvd_left _ _)) (h2b.trans (Nat.gcd_dvd_left _ _))
          (h2a.trans (Nat.gcd_dvd_right _ _))
        omega
      · exact ho'
    have := bfm_odd hb ha (Ne.symm hab) hb2 ha2 hob hcb
    rwa [Finset.pair_comm] at this
  · exact bfm_odd ha hb hab ha2 hb2 ho hca

end Alspach

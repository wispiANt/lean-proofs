module

public import AbelianSquares.Walk
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The nesting lemma: a finite integer function with many realised pairs gives long binary words
with many nonequivalent abelian squares. -/

namespace AbelianSquares

/-- Data for nesting: a function `f` on `[0, L)` with steps at most `F`, and a finite set `S` of
realised pairs with positive first entry in which second entries over the same first entry differ by
less than `K < L`. -/
structure Gadget (f : ℕ → ℤ) (L F K : ℕ) (S : Finset (ℕ × ℤ)) : Prop where
  hF : 1 ≤ F
  hK : 1 ≤ K
  hKL : K < L
  step : ∀ i, |f (i + 1) - f i| ≤ F
  real : ∀ s ∈ S, 0 < s.1 ∧ ∃ i, i + 2 * s.1 < L ∧ f (i + s.1) = f i + s.2 ∧
    f (i + 2 * s.1) = f i + 2 * s.2
  spread : ∀ s ∈ S, ∀ s' ∈ S, s.1 = s'.1 → s.2 - s'.2 < K

/-- One level of nesting. Block `i` is a copy of `T`, lifted by `i * c + H * (f i - f 0)`, and is
followed by `2 * F * H` steps that first rise and then stay level. -/
def nestFun (f : ℕ → ℤ) (F H n : ℕ) (T : ℕ → ℤ) (t : ℕ) : ℤ :=
  let M := n + 2 * F * H
  let c := T n - T 0 + F * H
  let base := fun i : ℕ => i * c + H * (f i - f 0)
  if t % M ≤ n then T (t % M) + base (t / M)
  else min (T n + base (t / M) + ((t % M : ℕ) - n)) (T 0 + base (t / M + 1))

lemma walk_nestFun {f : ℕ → ℤ} {F H n : ℕ} {T : ℕ → ℤ} (hF : 1 ≤ F) (hH : 1 ≤ H)
    (hf : ∀ i, |f (i + 1) - f i| ≤ F) (hT : Walk T) : Walk (nestFun f F H n T) := by
  intro t
  have hd : 1 ≤ F * H := Nat.mul_pos hF hH
  have hM : 0 < n + 2 * F * H := by nlinarith
  obtain ⟨i, r, hr, rfl⟩ : ∃ i r, r < n + 2 * F * H ∧ t = (n + 2 * F * H) * i + r :=
    ⟨t / (n + 2 * F * H), t % (n + 2 * F * H), Nat.mod_lt _ hM, (Nat.div_add_mod _ _).symm⟩
  have hbase : 0 ≤ (F * H : ℤ) + H * (f (i + 1) - f i) ∧
      (F * H : ℤ) + H * (f (i + 1) - f i) ≤ 2 * (F * H) := by
    have := abs_le.1 (hf i)
    have hH0 : (0 : ℤ) ≤ H := by positivity
    constructor <;> nlinarith
  have q1 : ((n + 2 * F * H) * i + r) / (n + 2 * F * H) = i := by
    rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hr, add_zero]
  have q2 : ((n + 2 * F * H) * i + r) % (n + 2 * F * H) = r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  set b := (F * H : ℤ) + H * (f (i + 1) - f i) with hb
  have hstep : ((i + 1 : ℕ) : ℤ) * (T n - T 0 + F * H) + H * (f (i + 1) - f 0) =
      i * (T n - T 0 + F * H) + H * (f i - f 0) + (T n - T 0) + b := by
    rw [hb]; push_cast; ring
  by_cases h : r + 1 < n + 2 * F * H
  · have q3 : ((n + 2 * F * H) * i + r + 1) / (n + 2 * F * H) = i := by
      rw [add_assoc, Nat.mul_add_div hM, Nat.div_eq_of_lt h, add_zero]
    have q4 : ((n + 2 * F * H) * i + r + 1) % (n + 2 * F * H) = r + 1 := by
      rw [add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
    simp only [nestFun, q1, q2, q3, q4, hstep]
    set B := (i : ℤ) * (T n - T 0 + F * H) + H * (f i - f 0)
    rcases lt_trichotomy r n with h1 | h1 | h1
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      rcases hT r with h2 | h2 <;> rw [h2] <;> [left; right] <;> ring
    · subst h1
      rw [ite_eq_left le_rfl, ite_eq_right (by omega)]
      push_cast; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      push_cast; omega
  · have h' : r + 1 = n + 2 * F * H := by omega
    have q3 : ((n + 2 * F * H) * i + r + 1) / (n + 2 * F * H) = i + 1 := by
      rw [add_assoc, h', ← Nat.mul_succ, Nat.mul_div_cancel_left _ hM]
    have q4 : ((n + 2 * F * H) * i + r + 1) % (n + 2 * F * H) = 0 := by
      rw [add_assoc, h', ← Nat.mul_succ, Nat.mul_mod_right]
    simp only [nestFun, q1, q2, q3, q4, hstep]
    set B := (i : ℤ) * (T n - T 0 + F * H) + H * (f i - f 0)
    have h'' : (r : ℤ) + 1 = n + 2 * (F * H) := by
      have : ((r + 1 : ℕ) : ℤ) = (n + 2 * F * H : ℕ) := by rw [h']
      push_cast at this; linarith
    have hr1 : n < r := by nlinarith
    rw [ite_eq_left (Nat.zero_le _), ite_eq_right (by omega)]
    omega

lemma nestFun_block (f : ℕ → ℤ) {F H n : ℕ} (T : ℕ → ℤ) (i r : ℕ) (hF : 1 ≤ F) (hH : 1 ≤ H)
    (hr : r ≤ n) : nestFun f F H n T ((n + 2 * F * H) * i + r) =
      T r + (i * (T n - T 0 + F * H) + H * (f i - f 0)) := by
  have hd : 1 ≤ F * H := Nat.mul_pos hF hH
  have hM : r < n + 2 * F * H := by nlinarith
  have q1 : ((n + 2 * F * H) * i + r) / (n + 2 * F * H) = i := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hM, add_zero]
  have q2 : ((n + 2 * F * H) * i + r) % (n + 2 * F * H) = r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hM]
  simp only [nestFun, q1, q2, ite_eq_left hr]

/-- The state after `j` levels. -/
structure Level (T : ℕ → ℤ) (n H : ℕ) (G : Finset (ℕ × ℤ)) : Prop where
  walk : Walk T
  real : ∀ g ∈ G, Realised T n g.1 g.2
  spread : ∀ g ∈ G, ∀ g' ∈ G, g.1 = g'.1 → g.2 - g'.2 < H

lemma Level.nest {f : ℕ → ℤ} {L F K : ℕ} {S : Finset (ℕ × ℤ)} (hS : Gadget f L F K S)
    {T : ℕ → ℤ} {n H : ℕ} {G : Finset (ℕ × ℤ)} (hH : 1 ≤ H) (hG : Level T n H G) :
    ∃ T' G', Level T' (L * n + (L - 1) * (2 * F * H)) (H * K) G' ∧ G'.card = S.card * G.card ∧
      ∀ g ∈ G', 0 < g.1 := by
  set M := n + 2 * F * H with hM
  have hd : 1 ≤ F * H := Nat.mul_pos hS.hF hH
  have hMn : n < M := by rw [hM]; nlinarith
  set c : ℤ := T n - T 0 + F * H with hc
  let φ : (ℕ × ℤ) × (ℕ × ℤ) → ℕ × ℤ := fun x =>
    (M * x.1.1 + x.2.1, H * x.1.2 + x.1.1 * c + x.2.2)
  have hsmall : ∀ g ∈ G, g.1 < M := fun g hg => by
    obtain ⟨i, hi, -⟩ := hG.real g hg; omega
  have hfst : ∀ x ∈ S ×ˢ G, ∀ y ∈ S ×ˢ G, (φ x).1 = (φ y).1 → x.1.1 = y.1.1 ∧ x.2.1 = y.2.1 := by
    intro x hx y hy e
    rw [Finset.mem_product] at hx hy
    have h1 := hsmall _ hx.2
    have h2 := hsmall _ hy.2
    have hM0 : 0 < M := by omega
    simp only [φ] at e
    have e1 := congrArg (· / M) e
    have e2 := congrArg (· % M) e
    simp only [Nat.mul_add_div hM0, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, Nat.mul_add_mod,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, add_zero] at e1 e2
    exact ⟨e1, e2⟩
  have hinj : Set.InjOn φ (S ×ˢ G : Finset _) := by
    intro x hx y hy e
    rw [Finset.mem_coe] at hx hy
    obtain ⟨e1, e2⟩ := hfst x hx y hy (congrArg Prod.fst e)
    rw [Finset.mem_product] at hx hy
    have e3 : H * x.1.2 + x.1.1 * c + x.2.2 = H * y.1.2 + y.1.1 * c + y.2.2 := congrArg Prod.snd e
    rw [e1] at e3
    have s1 := hG.spread _ hx.2 _ hy.2 e2
    have s2 := hG.spread _ hy.2 _ hx.2 e2.symm
    have hH0 : (0 : ℤ) < H := by exact_mod_cast hH
    have e4 : x.1.2 = y.1.2 := by
      rcases lt_trichotomy x.1.2 y.1.2 with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    have e5 : x.2.2 = y.2.2 := by rw [e4] at e3; linarith
    exact Prod.ext (Prod.ext e1 e4) (Prod.ext e2 e5)
  refine ⟨nestFun f F H n T, (S ×ˢ G).image φ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact walk_nestFun hS.hF hH hS.step hG.walk
  · intro g hg
    obtain ⟨⟨⟨p, v⟩, ⟨p', v'⟩⟩, hx, rfl⟩ := Finset.mem_image.1 hg
    rw [Finset.mem_product] at hx
    obtain ⟨-, i, hi, f1, f2⟩ := hS.real _ hx.1
    obtain ⟨r, hr, t1, t2⟩ := hG.real _ hx.2
    simp only at hi f1 f2 hr t1 t2
    refine ⟨M * i + r, ?_, ?_, ?_⟩
    · simp only [φ]
      have : i + 2 * p ≤ L - 1 := by omega
      have h1 : M * (i + 2 * p) ≤ M * (L - 1) := Nat.mul_le_mul_left _ this
      have h2 : L * n + (L - 1) * (2 * F * H) = M * (L - 1) + n := by
        obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
        rw [hM, Nat.add_sub_cancel]; ring
      rw [h2]; nlinarith
    · simp only [φ]
      rw [show M * i + r + (M * p + p') = M * (i + p) + (r + p') by ring, hM,
        nestFun_block f T _ _ hS.hF hH (by omega), nestFun_block f T _ _ hS.hF hH (by omega),
        f1, t1, hc]
      push_cast; ring
    · simp only [φ]
      rw [show M * i + r + 2 * (M * p + p') = M * (i + 2 * p) + (r + 2 * p') by ring, hM,
        nestFun_block f T _ _ hS.hF hH (by omega), nestFun_block f T _ _ hS.hF hH (by omega),
        f2, t2, hc]
      push_cast; ring
  · intro g hg g' hg' e
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hg'
    obtain ⟨e1, e2⟩ := hfst x hx y hy e
    rw [Finset.mem_product] at hx hy
    have s1 := hG.spread _ hx.2 _ hy.2 e2
    have s2 := hS.spread _ hx.1 _ hy.1 e1
    simp only [φ]
    rw [e1]; push_cast
    have : (x.1.2 - y.1.2 : ℤ) + 1 ≤ K := s2
    have hH0 : (0 : ℤ) < H := by exact_mod_cast hH
    nlinarith
  · rw [Finset.card_image_of_injOn hinj, Finset.card_product]
  · intro g hg
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hg
    rw [Finset.mem_product] at hx
    have := (hS.real _ hx.1).1
    have : 0 < M * x.1.1 := Nat.mul_pos (by omega) this
    simp only [φ]; omega

/-- **Nesting lemma.** -/
theorem nesting {f : ℕ → ℤ} {L F K : ℕ} {S : Finset (ℕ × ℤ)} (hS : Gadget f L F K S) (j : ℕ) :
    S.card ^ (j + 1) ≤ SQ (2 * F * L * L ^ (j + 1)) 2 := by
  have main : ∀ j : ℕ, ∃ T n G, Level T n (K ^ j) G ∧ G.card = S.card ^ j ∧
      (1 ≤ j → ∀ g ∈ G, 0 < g.1) ∧ n + 2 * F * L * K ^ j ≤ 2 * F * L * L ^ j := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun _ => 0, 0, {(0, 0)}, ⟨fun _ => Or.inl rfl, ?_, ?_⟩, by simp, by simp, by simp⟩
      · intro g hg; rw [Finset.mem_singleton.1 hg]; exact ⟨0, by simp⟩
      · intro g hg g' hg' _
        rw [Finset.mem_singleton.1 hg, Finset.mem_singleton.1 hg']; simp
    | succ j ih =>
      obtain ⟨T, n, G, hG, hc, -, hn⟩ := ih
      obtain ⟨T', G', h1, h2, h3⟩ := hG.nest hS (Nat.pow_pos hS.hK)
      refine ⟨T', _, G', by rwa [pow_succ], by rw [h2, hc, pow_succ, mul_comm], fun _ => h3, ?_⟩
      have hKL := hS.hKL
      obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
      have hl : K ≤ l := by omega
      rw [Nat.add_sub_cancel]
      have h4 := Nat.mul_le_mul_left (l + 1) hn
      have h5 : 2 * F * K ^ j * (l + 1) * K ≤ 2 * F * K ^ j * (l + 1) * l :=
        Nat.mul_le_mul_left _ hl
      have h6 : 0 ≤ 2 * F * K ^ j := Nat.zero_le _
      calc _ = (l + 1) * n + 2 * F * K ^ j * l + 2 * F * K ^ j * (l + 1) * K := by ring
        _ ≤ (l + 1) * n + 2 * F * K ^ j * (l + 1) + 2 * F * K ^ j * (l + 1) * l := by
          gcongr; omega
        _ = (l + 1) * (n + 2 * F * (l + 1) * K ^ j) := by ring
        _ ≤ _ := h4
        _ = _ := by ring
  obtain ⟨T, n, G, hG, hc, hp, hn⟩ := main (j + 1)
  rw [← hc]
  exact (card_le_SQ hG.walk G fun g hg => ⟨hp (by omega) g hg, hG.real g hg⟩).trans
    (SQ_mono_left (by omega) (by norm_num))

end AbelianSquares

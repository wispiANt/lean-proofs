module

public import FixedProof.PartnerDesignationGeometry
public import FixedProof.PartnerDesignationTail
public import FixedProof.Scores.L39D

@[expose] public section

open Finset LastTools
open scoped BigOperators Classical

namespace Last

set_option maxHeartbeats 1900000 in
/-- The conditional partner event in Proposition 60 is bounded
uniformly over the split into groups and their offsets. -/
theorem score_clip_terminal_partner_tail {r n m d K L t u : ℕ} {h η D C A V : ℝ}
    {F : Finset (Finset (Fin n))} {c : Fin n → ℝ}
    (cut : Cut r n t u d m K h η F) (frame : Frame r n t u d m K L)
    (hD : 0 ≤ D) (hc : Centred m c) (C0 : 0 ≤ C)
    (coords : ∀ x, |c x| ≤ C)
    (cross : ∀ i j : Fin n, i.val < m → m ≤ j.val → c i - c j ≤ 1)
    {X Y : Finset (Fin n)} (hX : X ⊆ IU n m) (hY : Y ⊆ OV n m)
    {j : ℤ} (hj : j ∈ Icc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ))
    (szX : (X.card : ℤ) = K + j) (szY : (Y.card : ℤ) = (d : ℤ) - K - j)
    (biasI : ((t - 1 : ℕ) : ℝ) / (IU n m \ X).card * |lin c X| ≤ A)
    (biasO : ((u + t - 1 : ℕ) : ℝ) / (OV n m \ Y).card * |lin c Y| ≤ A)
    (proxyI : ((t - 1 : ℕ) : ℝ) / (IU n m \ X).card * ∑ x ∈ IU n m, c x ^ 2 ≤ V)
    (proxyO : ((u + t - 1 : ℕ) : ℝ) / (OV n m \ Y).card * ∑ x ∈ OV n m, c x ^ 2 ≤ V)
    {a a' : ℕ} (groups : a + a' = r - 3) (z : ℤ) :
    let f := Test.scoreClip r m d K L D c F cut.shifted cross
    f.onOrders j X Y →
    E2 (IU n m \ X) (OV n m \ Y) (fun w v =>
      ii (Pre f.onOrders K ((d : ℤ) - K) a z w v ∧
        Suf f.onOrders K ((d : ℤ) - K) a' (1 - j - z) w v)) ≤
      4 * Real.exp (A - D / 4 + V * Real.exp (2 * C)) := by
  intro f term
  let B : ℤ := ((r - 1) * L : ℕ)
  let I := IU n m
  let O := OV n m
  let I₀ := I \ X
  let O₀ := O \ Y
  let M : ℤ := I₀.card
  let N : ℤ := O₀.card
  let e : ℤ := d - K
  let z' : ℤ := 1 - j - z
  let i := ((a : ℤ) + 1) * K + z
  let i' := M - ((a' : ℤ) + 1) * K - z'
  let o := ((a : ℤ) + 1) * e - z
  let o' := N - ((a' : ℤ) + 1) * e + z'
  let H := iv I₀.card i i'
  let R := iv O₀.card o' o
  let event (w : Od I₀) (v : Od O₀) := Pre f.onOrders K e a z w v ∧ Suf f.onOrders K e a' z' w v
  have hf : ∀ w v, event w v → (0 ≤ i ∧ i' ≤ M) ∧ (0 ≤ o' ∧ o ≤ N) := by
    intro w v ⟨pre, suf⟩
    have hz := G_le f.onOrders_nest a z _ _ pre
    have hz' := G_le f.onOrders_nest a' z' _ _ suf
    have bal : j + z + z' = 1 := by dsimp [z']; ring
    have hr := cut.hr
    have sumG : (a : ℤ) + a' + 3 = r := by omega
    have loz : -B ≤ z := by
      have hh := (mem_Icc.mp hj).2
      have eq : B = ((r : ℤ) - 1) * L := by
        dsimp [B]
        push_cast [Nat.cast_sub (show 1 ≤ r by omega)]
        rfl
      rw [eq]
      nlinarith only [bal, hh, hz', congrArg (· * (L : ℤ)) sumG,
        mul_nonneg (Nat.cast_nonneg a : (0 : ℤ) ≤ a) (Nat.cast_nonneg L)]
    have loz' : -B ≤ z' := by
      have hh := (mem_Icc.mp hj).2
      have eq : B = ((r : ℤ) - 1) * L := by
        dsimp [B]
        push_cast [Nat.cast_sub (show 1 ≤ r by omega)]
        rfl
      rw [eq]
      nlinarith only [bal, hh, hz, congrArg (· * (L : ℤ)) sumG,
        mul_nonneg (Nat.cast_nonneg a' : (0 : ℤ) ≤ a') (Nat.cast_nonneg L)]
    have Kfit : B ≤ K := by
      have hk : (r + 2) * ((r - 1) * L + r) ≤ K := frame.hK
      have one := Nat.mul_le_mul_right ((r - 1) * L + r) (show 1 ≤ r + 2 by omega)
      have w : (r - 1) * L ≤ K := by omega
      change (((r - 1) * L : ℕ) : ℤ) ≤ (K : ℤ)
      exact_mod_cast w
    have efit : 2 * B + (u : ℤ) + t ≤ e := by
      have big := frame.he
      have k := Nat.mul_le_mul_right ((r - 1) * L + r) (show 2 ≤ r + 2 by omega)
      have epos : 2 * ((r - 1) * L) + u + t + K ≤ d := by omega
      have cast : ((2 * ((r - 1) * L) + u + t + K : ℕ) : ℤ) ≤ d := by exact_mod_cast epos
      push_cast at cast
      change 2 * (((r - 1) * L : ℕ) : ℤ) + (u : ℤ) + t ≤ (d : ℤ) - K
      rw [Nat.cast_mul]
      linarith only [cast]
    have nEq : N = ((r : ℤ) - 1) * e - ((u : ℤ) + t) + j := by
      have hm : (m : ℤ) = t + r * K := by exact_mod_cast cut.hm
      have hu : (u : ℤ) + n = r * d := by exact_mod_cast cut.hu
      dsimp [N, O₀, O, e]
      rw [card_sdiff_of_subset hY, Nat.cast_sub (card_le_card hY), card_OV cut.mn,
        Nat.cast_sub cut.mn, szY]
      linarith only [hm, hu]
    have maxP : ((a : ℤ) + 1) * e - z ≤ N := by
      have hj' := (mem_Icc.mp hj).1
      have ep : 0 ≤ e := by
        dsimp [e]
        exact sub_nonneg.mpr (by exact_mod_cast cut.hKd)
      have gg : 0 ≤ ((r : ℤ) - 3 - a) * e := mul_nonneg (by omega) ep
      nlinarith only [gg, efit, nEq, loz, hj']
    have maxS : ((a' : ℤ) + 1) * e - z' ≤ N := by
      have hj' := (mem_Icc.mp hj).1
      have ep : 0 ≤ e := by
        dsimp [e]
        exact sub_nonneg.mpr (by exact_mod_cast cut.hKd)
      have gg : 0 ≤ ((r : ℤ) - 3 - a') * e := mul_nonneg (by omega) ep
      nlinarith only [gg, efit, nEq, loz', hj']
    have posP : 0 ≤ i := by
      dsimp [i]
      nlinarith only [loz, Kfit, mul_nonneg (Nat.cast_nonneg a : (0 : ℤ) ≤ a) (Nat.cast_nonneg K)]
    have posS : i' ≤ M := by
      dsimp [i']
      nlinarith only [loz', Kfit, mul_nonneg (Nat.cast_nonneg a' : (0 : ℤ) ≤ a') (Nat.cast_nonneg K)]
    exact ⟨⟨posP, posS⟩, ⟨(by dsimp [o']; linarith only [maxS]), maxP⟩⟩
  by_cases hex : ∃ w v, event w v
  · obtain ⟨w, v, h⟩ := hex
    have ht (w : Od I₀) (v : Od O₀) (h : event w v) := partner_designation_score cut hD hc cross
      groups frame.ht (j := j) (z := z) (z' := z') (by dsimp [z']; ring) hX hY szX szY w v (hf w v h)
        term h.1 h.2
    obtain ⟨hH, hR, _⟩ := ht w v h
    change (w.im H).card = t - 1 at hH
    change (v.im R).card = u + t - 1 at hR
    rw [w.card_im] at hH
    rw [v.card_im] at hR
    apply partner_exceptions_of_designations hX hY hc.1 hc.2 C0
      (fun x _ => coords x) (fun x _ => coords x) H R
      (by rwa [hH]) (by rwa [hR]) (by rwa [hH]) (by rwa [hR]) event
    intro w v hv
    exact (ht w v hv).2.2
  · have zero : E2 I₀ O₀ (fun w v => ii (event w v)) = 0 := by
      rw [← E2_const (U := I₀) (V := O₀) (0 : ℝ)]
      apply le_antisymm
      · exact E2_mono fun w v => (ii_false (fun h => hex ⟨w, v, h⟩)).le
      · exact E2_mono fun w v => ii_nonneg _
    change E2 I₀ O₀ (fun w v => ii (event w v)) ≤ _
    rw [zero]
    positivity

end Last

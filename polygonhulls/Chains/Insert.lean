module

public import Chains.Deform

/-! Adding a corner beyond an edge, by deforming the midpoint of the edge to it, and the change of area
when the tail of a polygon is translated. -/

@[expose] public section

noncomputable section
namespace Chains
open List

def mid (a b : Point) : Point := (1/2 : ℝ) • (a + b)

theorem turn_midpoint (a b c d : Point) :
    turn a b (mid c d) = (1/2) * turn a b c + (1/2) * turn a b d := by
  simp only [turn, det, mid, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

/-- The corner before the gap between `L1` and `L2` (cyclically) is `u`, the one after it is `v`.
If no strictly convex polygon with corners from `L1, z, L2` is larger, then `z` is not beyond `u v`. -/
theorem no_protrusion {β : Type*} (q : β → Point) (L1 L2 R : List β) (u v z : β)
    (hN : L2 ++ L1 = v :: R ++ [u])
    (conv : ∀ a b c, [a,b,c] <+ L1 ++ L2 → 0 < turn (q a) (q b) (q c))
    (bound : ∀ K, K <+ L1 ++ z :: L2 → 3 ≤ K.length →
      (∀ a b c, [a,b,c] <+ K → 0 < turn (q a) (q b) (q c)) →
      area2 (K.map q) ≤ area2 ((L1 ++ L2).map q)) :
    0 ≤ turn (q u) (q v) (q z) := by
  by_contra! hneg
  let p : Option β → Point := fun o => o.elim (mid (q v) (q u)) q
  let f : Option β → ℝ := fun o => o.elim 1 fun _ => 0
  set w := q z - mid (q v) (q u) with hw
  have hpf : ∀ o, p o + f o • w = q (o.getD z) := by
    rintro (_ | a) <;> simp [p, f, w]
  have hr : (v :: R ++ [u]).map some ++ [none] ~r L1.map some ++ none :: L2.map some := by
    rw [← hN]
    have := isRotated_append (l := L2.map some) (l' := L1.map some ++ [none])
    simpa only [map_append, append_assoc, cons_append, nil_append] using this
  have convN : ∀ a b c, [a,b,c] <+ v :: R ++ [u] → 0 < turn (q a) (q b) (q c) := by
    rw [← hN]
    exact triple_rotated (R := fun a b c => 0 < turn (q a) (q b) (q c))
      (fun a b c h => by rwa [← turn_cyc]) isRotated_append conv
  have key := deform (p := p) (f := f) (w := w) (M := area2 ((L1 ++ L2).map q))
    (area2_nonneg fun a b c h => by
      obtain ⟨l, hl, he⟩ := sublist_map_iff.mp h
      obtain ⟨a', b', c', rfl⟩ := length_eq_three.mp (by simpa using congrArg length he.symm)
      simp only [map_cons, map_nil, cons.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact (conv _ _ _ hl).le)
    (L1.map some ++ none :: L2.map some)
    (triple_rotated (R := fun a b c => 0 ≤ turn (p a) (p b) (p c) ∧
      (turn (p a) (p b) (p c) = 0 → 0 < turn (p a + f a • w) (p b + f b • w) (p c + f c • w)))
      (fun a b c h => ⟨by rw [← turn_cyc]; exact h.1, fun h0 => by
        rw [← turn_cyc]; exact h.2 (by rw [turn_cyc]; exact h0)⟩) hr (by
      intro a b c h
      obtain ⟨s, t, he, hs, ht⟩ := sublist_append_iff.mp h
      obtain ⟨s, hs', rfl⟩ := sublist_map_iff.mp hs
      rcases sublist_singleton.mp ht with rfl | rfl
      · obtain ⟨a', b', c', rfl⟩ := length_eq_three.mp (by simpa using congrArg length he.symm)
        simp only [map_cons, map_nil, append_nil, cons.injEq, and_true] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        have := convN _ _ _ hs'
        exact ⟨this.le, fun h => absurd h this.ne'⟩
      · obtain ⟨a', b', rfl⟩ := length_eq_two.mp (by simpa using congrArg length he.symm)
        simp only [map_cons, map_nil, cons_append, nil_append, cons.injEq, and_true] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        have h1 : a' = v ∨ 0 < turn (q a') (q b') (q v) := by
          rcases sublist_cons_iff.mp (show [a', b'] <+ v :: (R ++ [u]) from hs') with h | ⟨r, hr, h⟩
          · right; rw [← turn_cyc]; exact convN _ _ _ (Sublist.cons_cons v h)
          · left; exact (cons.inj hr).1
        have h2 : b' = u ∨ 0 < turn (q a') (q b') (q u) := by
          obtain ⟨s, t, he, hs, ht⟩ := sublist_append_iff.mp hs'
          rcases sublist_singleton.mp ht with rfl | rfl
          · right
            rw [append_nil] at he; subst he
            exact convN _ _ _ (hs.append (Sublist.refl [u]))
          · left
            have := congrArg getLast? he
            simpa using this
        change 0 ≤ turn (q a') (q b') (mid (q v) (q u)) ∧ (turn (q a') (q b') (mid (q v) (q u)) = 0 → _)
        rw [turn_midpoint]
        rw [hpf, hpf, hpf]
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · simp only [turn_mid, turn_right, mul_zero, add_zero, le_refl, true_and, forall_const,
            Option.getD_some, Option.getD_none]
          rw [turn_swap]; linarith
        · simp only [turn_mid, mul_zero, zero_add]
          exact ⟨by linarith, fun h => by linarith⟩
        · simp only [turn_right, mul_zero, add_zero]
          exact ⟨by linarith, fun h => by linarith⟩
        · exact ⟨by linarith, fun h => by linarith⟩))
    (by
      intro K hK h3 hc
      have hm : (K.map fun o => p o + f o • w) = (K.map fun o => o.getD z).map q := by
        rw [map_map]; exact map_congr_left fun o _ => hpf o
      rw [hm]
      refine bound _ (by simpa using hK.map fun o => o.getD z) (by simpa using h3) ?_
      intro a b c h
      obtain ⟨l, hl, he⟩ := sublist_map_iff.mp h
      obtain ⟨a', b', c', rfl⟩ := length_eq_three.mp (by simpa using congrArg length he.symm)
      simp only [map_cons, map_nil, cons.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      simpa only [hpf] using hc _ _ _ hl)
  have hm : ((L1.map some ++ none :: L2.map some).map fun o => p o + f o • w) =
      (L1 ++ z :: L2).map q := by
    simp [hpf, Function.comp_def]
  rw [hm] at key
  have r1 : (L1 ++ z :: L2).map q ~r q u :: q z :: q v :: R.map q := by
    have : L1 ++ z :: L2 ~r u :: z :: v :: R := by
      refine (show L1 ++ z :: L2 ~r z :: (L2 ++ L1) by simpa using isRotated_append (l := L1) (l' := z :: L2)).trans ?_
      rw [hN]
      simpa using isRotated_append (l := z :: v :: R) (l' := [u])
    simpa using this.map q
  have r2 : (L1 ++ L2).map q ~r q u :: q v :: R.map q := by
    have : L1 ++ L2 ~r u :: v :: R := by
      refine isRotated_append.trans ?_
      rw [hN]
      simpa using isRotated_append (l := v :: R) (l' := [u])
    simpa using this.map q
  rw [area2_rotated r1, area2_rotated r2, area2_drop, turn_cyc, turn_swap, turn_cyc, turn_cyc] at key
  linarith

/-! ### Translating the tail -/

theorem chain_join {X Y : List Point} (hX : X ≠ []) (hY : Y ≠ []) :
    chain (X ++ Y) = chain X + det (X.getLast hX) (Y.head hY) + chain Y := by
  induction X with
  | nil => exact absurd rfl hX
  | cons a X ih =>
    cases X with
    | nil => cases Y with
      | nil => exact absurd rfl hY
      | cons b Y => simp [chain]
    | cons b X =>
      have := ih (by simp)
      simp only [cons_append, chain, getLast_cons_cons] at this ⊢
      rw [this]; ring

theorem area2_eq {X : List Point} (h : X ≠ []) :
    area2 X = chain X + det (X.getLast h) (X.head h) := by
  cases X with
  | nil => exact absurd rfl h
  | cons a X => simp only [area2]; rw [chain_join (by simp) (by simp)]; simp [chain]

theorem chain_translate (w : Point) {X : List Point} (h : X ≠ []) :
    chain (X.map (· + w)) = chain X + det w (X.getLast h - X.head h) := by
  induction X with
  | nil => exact absurd rfl h
  | cons a X ih =>
    cases X with
    | nil => simp [chain, det]
    | cons b X =>
      have := ih (by simp)
      simp only [map_cons, chain, getLast_cons_cons, head_cons] at this ⊢
      rw [this]; simp [det]; ring

theorem area2_translate (w : Point) (X : List Point) : area2 (X.map (· + w)) = area2 X := by
  by_cases h : X = []
  · simp [h]
  rw [area2_eq (by simpa using h), area2_eq h, chain_translate w h, getLast_map, head_map]
  simp [det]; ring

/-- First-order change of the area, exact for translations of the tail. -/
theorem area2_shift (w : Point) {X Y : List Point} (hX : X ≠ []) (hY : Y ≠ []) :
    area2 (X ++ Y.map (· + w)) = area2 (X ++ Y) +
      det w (X.head hX + Y.getLast hY - X.getLast hX - Y.head hY) := by
  rw [area2_eq (by simp [hX]), area2_eq (by simp [hX]), chain_join hX (by simpa using hY),
    chain_join hX hY, chain_translate w hY]
  simp only [getLast_append_of_ne_nil _ hY, head_append_of_ne_nil hX,
    getLast_append_of_ne_nil (l' := Y.map _) _ (by simpa using hY), getLast_map, head_map]
  simp [det]; ring

end Chains

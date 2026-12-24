module

public import OddHulls.C.Value

/-! Meaning of the checker, last part: `item = true` bounds every star and every triangle with whole masses. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C.Check
open Real
open Chains (ang)
open EvenHulls (det dot)
variable {c : Cst} {A B : ℝ}

theorem nat_of_mem {a : ℝ} (h : a ∈ AddSubgroup.zmultiples (1 : ℝ)) (h0 : 0 ≤ a) : ∃ n : ℕ, a = n := by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  rw [← hn, zsmul_one] at h0 ⊢
  exact ⟨n.toNat, by exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast h0)).symm⟩

theorem beq_ne {e d : ℕ} (h : e ≠ d) : Nat.beq e d = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')

/-- What `item` checks, without the forced values. -/
structure ItemOk (c : Cst) (T : Tab) (cap : ℕ) (ls : List ℕ) (q e X : ℕ) : Prop where
  pair : ∀ a b, a + b + e ≤ q →
    baseN c q + (value c (tips T cap) cap q ls a + value c (tips T cap) cap q ls b) ≤ X
  tri : if e = 0 then triLen c (q + 1) X = true else triAll T (q + 1) X = true
  two : e ≤ 2
  line : e = 2 → ∀ a b, a + b + 1 = q →
    baseN c q + (value c (tips T cap) cap q ls a + value c (tips T cap) cap q ls b) ≤ X ∨ lines c T a b X = true

theorem item_ok {T : Tab} {cap : ℕ} {ls : List ℕ} {q e X : ℕ} (h : item c T cap ls q e X = true) :
    ItemOk c T cap ls q e X := by
  have hf : ∀ (x : ℕ) (f : ℕ → Bool), force x f = f x := fun x f => force_eq x f
  rw [item, forceList_eq hf, forceList_eq hf, force_eq] at h
  set G := tips T cap
  have hV : ∀ a ≤ q, ((List.range (q + 1)).map (value c G cap q ls)).getD a 0 = value c G cap q ls a := fun a ha => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show a < q + 1 by omega)]
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun a b hab => ?_, ?_, ?_, ?_⟩
  · have := Nat.le_of_ble_eq_true (upto_true (upto_true h1 a (by omega)) b (by omega))
    rw [hV a (by omega), hV b (by omega)] at this; exact this
  · rcases Nat.eq_zero_or_pos e with he | he
    · subst he; exact h2
    · rw [beq_ne (by omega)] at h2; rw [ite_eq_right (by omega)]; exact h2
  · by_cases he : e = 2
    · omega
    · rw [beq_ne he] at h3; have := Nat.le_of_ble_eq_true h3; omega
  · rintro rfl a b hab
    have := upto_true (show upto q _ = true from h3) a (by omega)
    rw [hV a (by omega), hV _ (by omega), show q - 1 - a = b by omega, Bool.or_eq_true] at this
    exact this.imp Nat.le_of_ble_eq_true id

theorem item_star (ok : c.Ok A B) {M cap : ℕ} {ls : List ℕ} {q e X : ℕ} (hM : cap < M) (he : e ≠ 0 → q + 1 ≤ M)
    (h : ItemOk c (tab c M) cap ls q e X) {p : ℤ} {one : Prop} {Y : ℝ}
    (hS : Star c.k 0 (wnorm c.k A B) (AddSubgroup.zmultiples 1) q 0 (ray c.k 0 p) one Y) : Y * D ≤ X := by
  have hk := ok.hk
  haveI : NeZero c.k := ⟨by omega⟩
  obtain ⟨W, z, i, j, a', b', S⟩ := data_of_star hS
  obtain ⟨a, rfl⟩ := nat_of_mem S.mem.2.1 S.a0
  obtain ⟨b, rfl⟩ := nat_of_mem S.mem.2.2 S.b0
  have hab : a + b ≤ q := by exact_mod_cast S.le_sum
  have by_pair : baseN c q + (value c (tips (tab c M) cap) cap q ls a + value c (tips (tab c M) cap) cap q ls b) ≤ X →
      Y * D ≤ X := fun h1 => by
    have h2 := S.bound hk (hub_wnorm hk ok.ho ok.A0 ok.B0 ok.hAB) (pays_value ok hM p q ls a) (pays_value ok hM p q ls b)
    have h3 := base_le ok q
    have h4 : ((baseN c q : ℕ) : ℝ) + ((value c (tips (tab c M) cap) cap q ls a : ℕ) + (value c (tips (tab c M) cap) cap q ls b : ℕ)) ≤ X := by
      exact_mod_cast h1
    have h5 := mul_le_mul_of_nonneg_right h2 D_pos.le
    rw [zero_add, add_mul, add_mul, div_mul_cancel₀ _ D_pos.ne', div_mul_cancel₀ _ D_pos.ne'] at h5
    exact h5.trans ((add_le_add (add_le_add h3 le_rfl) le_rfl).trans ((add_assoc _ _ _).le.trans h4))
  rcases Nat.lt_or_ge q (a + b + e) with h1 | h1
  · have he0 : e ≠ 0 := by omega
    have hq := he he0
    have h2 := h.two
    rcases Nat.lt_or_ge (a + b) q with h3 | h3
    · have h4 : e = 2 := by omega
      rcases h.line h4 a b (by omega) with h5 | h5
      · exact by_pair h5
      · exact lines_ok ok (by omega) (by omega) h5 (by omega) S
    · have h4 : a + b = q := by omega
      have h5 := h.tri
      rw [ite_eq_right he0] at h5
      obtain ⟨l, hl⟩ := S.exact hk ok.ho ok.A0 ok.B0 ok.hAB (ρ := 0) (by omega) (by rw [← h4]; push_cast; ring)
      obtain ⟨u₁, u₂, u₃, r1, r2, r3, hu⟩ := triAll_le ok hq h5 (a := a) (b := b) (e := 1) (by omega) i.val j.val p
      have r3' := r3.swap
      rw [neg_sub, Nat.cast_one] at r3'
      rw [Nat.cast_one] at r2
      refine le_trans (mul_le_mul_of_nonneg_right (hl u₁ u₃ u₂ (fun y => ?_) r3' r2) D_pos.le) (le_trans (le_of_eq ?_) hu)
      · have := r1.turn y
        refine le_trans (le_of_eq ?_) this
        push_cast; ring_nf
      · push_cast; ring
  · exact by_pair (h.pair a b (by omega))

theorem item_triangle (ok : c.Ok A B) {M cap : ℕ} {ls : List ℕ} {q e X : ℕ} (he : e ≠ 0 → q + 1 ≤ M)
    (h : ItemOk c (tab c M) cap ls q e X) {Y : ℝ}
    (hS : Triangle c.k 0 (wnorm c.k A B) (AddSubgroup.zmultiples 1) (q + 1) Y) : Y * D ≤ X := by
  have hk := ok.hk
  by_cases h0 : e = 0
  · have h1 := h.tri
    rw [ite_eq_left h0, triLen, Bool.and_eq_true] at h1
    have h2 : 3 * (c.A : ℝ) ≤ (q + 1) * D := by exact_mod_cast Nat.le_of_ble_eq_true h1.1
    have h3 : 2886752 * ((q : ℝ) + 1) ^ 2 + (((17320509 * (c.A * (q + 1)) / D : ℕ) : ℝ) + 1) ≤ X := by
      exact_mod_cast Nat.le_of_ble_eq_true h1.2
    have h4 := up_div (17320509 * (c.A * (q + 1))) (y := D) (by norm_num)
    have hA := ok.hA
    have b := triangle_bound (β := A) ok.A0 (by
      refine le_of_mul_le_mul_right ?_ D_pos
      linarith) (Triangle.mono (fun z => wnorm_le_len hk ok.B0 ok.hBA z) hS)
    have s0 : (0 : ℝ) < √3 := by positivity
    have s3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
    have s1 : √3 ≤ 1.7320509 := by rw [sqrt_le_left (by norm_num)]; norm_num
    have e1 : ∀ w : ℝ, w ^ 2 / (2 * √3) = √3 * w ^ 2 / 6 := fun w => by
      field_simp; linear_combination (-2 * w ^ 2) * s3
    rw [e1] at b
    have q0 : (0 : ℝ) ≤ q + 1 := by positivity
    have b1 : √3 * ((q : ℝ) + 1) ^ 2 / 6 * D ≤ 2886752 * ((q : ℝ) + 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_right s1 (sq_nonneg ((q : ℝ) + 1))
      push_cast; linarith [sq_nonneg ((q : ℝ) + 1)]
    have b2 : √3 * A * ((q : ℝ) + 1) * D ≤ 17320509 * (c.A * (q + 1)) / D := by
      calc _ = √3 * (A * D * (q + 1)) := by ring
        _ ≤ 1.7320509 * (c.A * (q + 1)) := mul_le_mul s1 (mul_le_mul_of_nonneg_right hA q0)
            (mul_nonneg (mul_nonneg ok.A0 D_pos.le) q0) (by norm_num)
        _ = _ := by push_cast; ring
    have b3 := mul_le_mul_of_nonneg_right b D_pos.le
    push_cast at h4 b1 b2 b3 ⊢
    linarith
  · obtain ⟨a', b', c', i, j, l, h1, h2, h3, ha, hb, hc, hs, hX⟩ := hS
    obtain ⟨a, rfl⟩ := nat_of_mem h1 ha
    obtain ⟨b, rfl⟩ := nat_of_mem h2 hb
    obtain ⟨f, rfl⟩ := nat_of_mem h3 hc
    have h5 := h.tri
    rw [ite_eq_right h0] at h5
    obtain ⟨u₁, u₂, u₃, r1, r2, r3, hu⟩ := triAll_le ok (he h0) h5 (a := a) (b := b) (e := f) (by exact_mod_cast hs) i j l
    exact (mul_le_mul_of_nonneg_right (hX.trans (triangle_le hk ok.A0 ok.B0 ha hb hc r1 r2 r3)) D_pos.le).trans hu

end OddHulls.C.Check

module

public import StarProof.Part.State

@[expose] public section

open Finset
namespace Parts
open StarProofLastStretch
open Slices
variable {V U P W : Finset ℕ} {F : Finset ℕ → ℝ} {u l a b : ℕ} {q : ℝ}

/-- Cantelli -/
theorem cantelli {X : Finset ℕ → ℝ} {m t S : ℝ} (hb : b ≤ V.card) (hm : avg V b X = m) (ht : 0 < t) {A : Finset ℕ → Prop}
    (hA : ∀ B ⊆ V, B.card = b → A B → m + t ≤ X B)
    (h : avg V b (fun B => (X B - m) ^ 2) ≤ S) : avg V b (fun B => ind (A B)) ≤ S / (S + t ^ 2) := by
  have hS : 0 ≤ S := (avg_nonneg fun _ _ _ => sq_nonneg _).trans h
  have h1 : avg V b (fun B => ind (A B)) * (t + S/t) ^ 2 ≤ avg V b (fun B => (X B - m) ^ 2 + 2 * (S/t) * (X B - m) + (S/t)^2) := by
    rw [← avg_mul_right]
    refine avg_mono fun B hB hc => ?_
    by_cases h1 : A B
    · rw [ind_of h1, one_mul]
      have := hA B hB hc h1
      have h2 : 0 ≤ S / t := by positivity
      refine (pow_le_pow_left₀ (by positivity) (by linarith : t + S/t ≤ X B - m + S/t) 2).trans_eq (by ring)
    · rw [ind_not h1, zero_mul]
      nlinarith [sq_nonneg (X B - m + S/t)]
  rw [avg_add, avg_add, avg_mul_left, avg_sub, hm, avg_const hb, avg_const hb, sub_self, mul_zero, add_zero] at h1
  rw [le_div_iff₀ (by positivity)]
  have e1 : (t + S/t)^2 = (S + t^2)^2 / t^2 := by field_simp; ring
  have h2 := h1.trans (add_le_add h le_rfl)
  have e2 : S + (S/t)^2 = S * (S + t^2) / t^2 := by field_simp; ring
  rw [e1, e2, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)] at h2
  have h3 : 0 < S + t^2 := by positivity
  exact le_of_mul_le_mul_right (by linarith) h3

/-- the last remaining point misses more than `s` only with small probability -/
theorem last_tail (r : Rate l q) (hu : 1 ≤ u) (bounds : UnitBounds F) {x s C : ℝ} (hxs : x < s)
    (hC : ∀ m, 0 ≤ m → m ≤ x → m ≤ 1 → q^2 * (m - m^2) / (q^2 * (m - m^2) + (s - m)^2) ≤ C) :
    ∀ b ≤ u, ∀ V : Finset ℕ, V.card = l * u + b → Inc V F → ld V u F ≤ x →
      avg V b (fun P => ind (s < ld (V \ P) u F)) ≤ C := by
  have hl := r.hl
  have hlu : 37 * u ≤ l * u := Nat.mul_le_mul_right _ hl
  intro b
  induction b with
  | zero =>
    intro _ V _ _ hx
    have h0 : 0 ≤ ld V u F := ld_nonneg bounds.lo
    rw [avg_zero, sdiff_empty, ind_not (by linarith)]
    have h01 : ld V u F ≤ 1 := avg_le (by
      have := card_erase_of_mem (top_mem (V := V) (card_pos.mp (by omega))); omega) fun _ _ _ => bounds.hi _
    refine le_trans ?_ (hC _ h0 hx h01)
    have : 0 ≤ ld V u F - ld V u F ^ 2 := by nlinarith
    positivity
  | succ b ih =>
    intro hb V hV hinc hx
    have hne : V.Nonempty := card_pos.mp (by omega)
    set v := top V with hv
    have hvV : v ∈ V := top_mem hne
    set U := V.erase v with hU
    have hUc : U.card = l * u + b := by rw [hU, card_erase_of_mem hvV]; omega
    have h1 : avg U b (fun P => ind (s < ld (V \ insert v P) u F)) ≤ C := by
      have h2 := ih (by omega) U hUc (hinc.mono (erase_subset _ _)) ((ld_step hu (by omega) hinc).trans hx)
      refine le_trans (le_of_eq (avg_congr fun P _ _ => ?_)) h2
      congr 3
      ext z; simp only [mem_sdiff, mem_insert, hU, mem_erase]; tauto
    have h2 : avg U (b+1) (fun P => ind (s < ld (V \ P) u F)) ≤ C := by
      set G : Finset ℕ → ℝ := fun A => F (insert v A) with hG
      have e : ∀ P ⊆ U, ld (V \ P) u F = avg (U \ P) (u-1) G := by
        intro P hP
        have hvP : v ∉ P := fun e => (mem_erase.mp (hP e)).1 rfl
        have : top (V \ P) = v := top_eq (mem_sdiff.mpr ⟨hvV, hvP⟩) fun x hx => le_top (mem_sdiff.mp hx).1
        unfold ld
        rw [this, ← erase_sdiff_comm]
      have hm : avg U (b+1) (fun P => avg (U \ P) (u-1) G) = ld V u F := avg_disj (V := U) (a := u-1) (b := b+1) (by omega) G
      have h0 : 0 ≤ ld V u F := ld_nonneg bounds.lo
      have h01 : ld V u F ≤ 1 := avg_le (V := U) (a := u-1) (by omega) fun _ _ _ => bounds.hi _
      refine le_trans ?_ (hC _ h0 hx h01)
      have hd := dev (V := U) (F := G) (a := u-1) (b := b+1) (by omega) (by omega) (c := l) ?_ ⟨fun _ => bounds.lo _, fun _ => bounds.hi _⟩
      · rw [show (l:ℝ) = ((l+1:ℕ):ℝ) - 1 by push_cast; ring] at hd
        have hd' := r.of_dev hd
        have hc := cantelli (V := U) (b := b+1) (A := fun P => s < ld (V \ P) u F) (by omega) hm
          (t := s - ld V u F) (by linarith) (fun P hP _ hA => by rw [e P hP] at hA; linarith) hd'
        exact hc
      · rw [hUc, Nat.cast_sub hu]; push_cast
        have b1 : (b:ℝ) + 1 ≤ u := by exact_mod_cast hb
        have b0 : (0:ℝ) ≤ b := Nat.cast_nonneg _
        have l1 := r.lR
        have a1 : (l:ℝ) * (b+1) ≤ l * u + b - (u - 1) := by nlinarith
        have a2 : (l:ℝ) * (u - 1) ≤ l * u + b - (b + 1) := by nlinarith
        calc (l:ℝ)^2 * ((u-1)*(b+1)) = (l * (b+1)) * (l * (u-1)) := by ring
          _ ≤ _ := mul_le_mul a1 a2 (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
    rw [avg_split hvV (by omega)]
    have q0 : 0 ≤ ((b:ℝ)+1) / V.card := by positivity
    have q1 : ((b:ℝ)+1) / V.card ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (by omega : 0 < V.card))]
      exact_mod_cast (by omega : b + 1 ≤ V.card)
    have := mul_le_mul_of_nonneg_left h1 q0
    have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - ((b:ℝ)+1) / V.card)
    linarith

/-! ### monotonicity -/
theorem swap {x y : ℕ} (hx : x ∉ W) (hy : y ∉ W) (h : ∀ A ⊆ W, F (insert x A) ≤ F (insert y A)) (ha : a ≤ W.card + 1) :
    avg (insert x W) a F ≤ avg (insert y W) a F := by
  rcases a with _ | a
  · simp [avg_zero]
  · have c1 : (insert x W).card = W.card + 1 := card_insert_of_notMem hx
    have c2 : (insert y W).card = W.card + 1 := card_insert_of_notMem hy
    rw [avg_split (mem_insert_self x W) (by omega), avg_split (mem_insert_self y W) (by omega), erase_insert hx,
      erase_insert hy, c1, c2]
    have := avg_mono (V := W) (a := a) fun A hA _ => h A hA
    gcongr

theorem inc_pair {x y : ℕ} (hF : Inc V F) (hxV : x ∈ V) (hyV : y ∈ V) (hW : W ⊆ V) (hx : x ∉ W) (hy : y ∉ W) (hxy : x < y) :
    ∀ A ⊆ W, F (insert x A) ≤ F (insert y A) := by
  intro A hA
  have := hF (insert x A) (insert_subset hxV (hA.trans hW)) x (mem_insert_self _ _) y hyV
    (by rw [mem_insert]; exact fun e => e.elim hxy.ne' fun e => hy (hA e)) hxy
  rwa [erase_insert fun e => hx (hA e)] at this

theorem ld_swap {x y : ℕ} (hF : Inc V F) (hxV : x ∈ V) (hyV : y ∈ V) (hW : W ⊆ V) (hx : x ∉ W) (hy : y ∉ W) (hxy : x < y)
    (hu : u - 1 ≤ W.card) : ld (insert x W) u F ≤ ld (insert y W) u F := by
  have hp := inc_pair hF hxV hyV hW hx hy hxy
  rcases W.eq_empty_or_nonempty with rfl | hne
  · have t1 : top (insert x (∅ : Finset ℕ)) = x := top_eq (by simp) (by simp)
    have t2 : top (insert y (∅ : Finset ℕ)) = y := top_eq (by simp) (by simp)
    unfold ld; rw [t1, t2, erase_insert hx, erase_insert hy]
    exact avg_mono fun A hA _ => hp A hA
  set w := top W with hw
  have hwW : w ∈ W := top_mem hne
  have hle : ∀ z ∈ W, z ≤ w := fun z hz => le_top hz
  have hwx : w ≠ x := fun e => hx (e ▸ hwW)
  have hwy : w ≠ y := fun e => hy (e ▸ hwW)
  have hcW := card_erase_add_one hwW
  rcases lt_or_gt_of_ne hwx with h1 | h1
  · have t1 : top (insert x W) = x := top_eq (mem_insert_self _ _) fun z hz =>
      (mem_insert.mp hz).elim (fun e => e.le) fun h => (hle z h).trans h1.le
    have t2 : top (insert y W) = y := top_eq (mem_insert_self _ _) fun z hz =>
      (mem_insert.mp hz).elim (fun e => e.le) fun h => (hle z h).trans (h1.trans hxy).le
    unfold ld; rw [t1, t2, erase_insert hx, erase_insert hy]
    exact avg_mono fun A hA _ => hp A hA
  have t1 : top (insert x W) = w := top_eq (mem_insert_of_mem hwW) fun z hz =>
      (mem_insert.mp hz).elim (fun e => e ▸ h1.le) fun h => hle z h
  have e1 : (insert x W).erase w = insert x (W.erase w) := erase_insert_of_ne hwx.symm
  have hxW : x ∉ W.erase w := fun e => hx (mem_of_mem_erase e)
  have hWe : W.erase w ⊆ V := (erase_subset _ _).trans hW
  rcases lt_or_gt_of_ne hwy with h2 | h2
  · have t2 : top (insert y W) = y := top_eq (mem_insert_self _ _) fun z hz =>
      (mem_insert.mp hz).elim (fun e => e.le) fun h => (hle z h).trans h2.le
    unfold ld; rw [t1, t2, e1, erase_insert hy]
    have a1 : avg (insert x (W.erase w)) (u-1) (fun A => F (insert w A)) ≤
        avg (insert x (W.erase w)) (u-1) (fun A => F (insert y A)) := by
      refine avg_mono fun A hA _ => ?_
      have hwA : w ∉ A := fun e => by
        rcases mem_insert.mp (hA e) with h | h
        · exact hwx h
        · exact (mem_erase.mp h).1 rfl
      have hyA : y ∉ A := fun e => by
        rcases mem_insert.mp (hA e) with h | h
        · exact hxy.ne' h
        · exact hy (mem_of_mem_erase h)
      exact inc_pair hF (hW hwW) hyV (hA.trans (insert_subset hxV hWe)) hwA hyA h2 A Subset.rfl
    have a2 : avg (insert x (W.erase w)) (u-1) (fun A => F (insert y A)) ≤ avg (insert w (W.erase w)) (u-1) (fun A => F (insert y A)) := by
      refine swap hxW (notMem_erase _ _) ?_ (by omega)
      have hi := hF.ins hyV
      exact inc_pair hi (mem_erase.mpr ⟨hxy.ne, hxV⟩) (mem_erase.mpr ⟨hwy, hW hwW⟩)
        (fun z hz => mem_erase.mpr ⟨fun e => hy (e ▸ mem_of_mem_erase hz), hWe hz⟩) hxW (notMem_erase _ _) h1
    rw [insert_erase hwW] at a2
    exact a1.trans a2
  · have t2 : top (insert y W) = w := top_eq (mem_insert_of_mem hwW) fun z hz =>
      (mem_insert.mp hz).elim (fun e => e ▸ h2.le) fun h => hle z h
    have e2 : (insert y W).erase w = insert y (W.erase w) := erase_insert_of_ne hwy.symm
    have hyW : y ∉ W.erase w := fun e => hy (mem_of_mem_erase e)
    unfold ld; rw [t1, t2, e1, e2]
    refine swap hxW hyW ?_ (by omega)
    exact inc_pair (hF.ins (hW hwW)) (mem_erase.mpr ⟨hwx.symm, hxV⟩) (mem_erase.mpr ⟨hwy.symm, hyV⟩)
      (fun z hz => mem_erase.mpr ⟨(mem_erase.mp hz).1, hWe hz⟩) hxW hyW hxy

/-- the two operators decrease when a removed point is replaced by a larger one -/
theorem anti (hF : Inc V F) {x y : ℕ} (hP : P ⊆ V) (hx : x ∈ P) (hy : y ∈ V) (hyP : y ∉ P) (hxy : x < y)
    (h : u + P.card ≤ V.card) : avg (V \ insert y (P.erase x)) u F ≤ avg (V \ P) u F ∧
      ld (V \ insert y (P.erase x)) u F ≤ ld (V \ P) u F := by
  set W := (V \ P).erase y with hW
  have hyM : y ∈ V \ P := mem_sdiff.mpr ⟨hy, hyP⟩
  have e1 : V \ P = insert y W := (insert_erase hyM).symm
  have e2 : V \ insert y (P.erase x) = insert x W := by
    ext z
    simp only [hW, mem_sdiff, mem_insert, mem_erase, not_or, not_and, not_not]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hz : z = x
      · exact Or.inl hz
      · exact Or.inr ⟨h2, h1, fun e => hz (by_contra fun hn => (h3 hn) e)⟩
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨hP hx, hxy.ne, fun hn => absurd rfl hn⟩
      · exact ⟨h2, h1, fun _ => h3⟩
  have hxW : x ∉ W := fun e => (mem_sdiff.mp (mem_of_mem_erase e)).2 hx
  have hyW : y ∉ W := notMem_erase _ _
  have hWV : W ⊆ V := (erase_subset _ _).trans sdiff_subset
  have hc : W.card + 1 = V.card - P.card := by rw [hW, card_erase_add_one hyM, card_sdiff_of_subset hP]
  rw [e1, e2]
  exact ⟨swap hxW hyW (inc_pair hF (hP hx) hy hWV hxW hyW hxy) (by omega),
    ld_swap hF (hP hx) hy hWV hxW hyW hxy (by omega)⟩

end Parts

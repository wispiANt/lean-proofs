module

public import StarProof.Part.CaseA2

@[expose] public section

open Finset
namespace Parts
open StarProofLastStretch
open Slices
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {V U P : Finset ℕ} {D : ι → Finset ℕ → Prop}
  {u l v w a : ℕ} {F : Finset ℕ → ℝ} {i : ι} {q τ : ℝ}

/-- the third failure, by the acceptance `α` instead of the variance `1/4` -/
theorem fracB {m β q : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hq : 0 < q) (hm0 : 0 ≤ m) (hm : m ≤ β + β * q) (hm1 : m ≤ 1)
    (hs : β + 5 * β * q < 1) :
    q^2 * (m - m^2) / (q^2 * (m - m^2) + (β + 5 * β * q - m)^2) ≤ (1 - β) / (16 * β ^ 2) := by
  set c := 1 - (β + 5 * β * q) with hc
  set d := β + 5 * β * q - m with hd
  have hc0 : 0 < c := by linarith
  have he : 0 < 4 * β * q := by positivity
  have hde : 4 * β * q ≤ d := by linarith
  have hd0 : 0 < d := by linarith
  have h1 : 0 ≤ q^2 * (m - m^2) := mul_nonneg (sq_nonneg _) (by nlinarith)
  have h2 : q^2 * (m - m^2) ≤ q^2 * (c + d) := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have h3 : (c + d) * (4 * β * q)^2 ≤ (c + 4 * β * q) * d ^ 2 := by
    have a1 : c * (4 * β * q)^2 ≤ c * d^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hde 2) hc0.le
    have a2 : (d * (4 * β * q)) * (4 * β * q) ≤ (d * (4 * β * q)) * d := mul_le_mul_of_nonneg_left hde (by positivity)
    nlinarith
  have h4 : (c + 4 * β * q) * d^2 ≤ (1 - β) * d^2 := mul_le_mul_of_nonneg_right (by nlinarith [mul_pos hβ hq]) (sq_nonneg _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc q^2 * (m - m^2) * (16 * β^2) ≤ q^2 * (c + d) * (16 * β^2) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (c + d) * (4 * β * q)^2 := by ring
    _ ≤ (1 - β) * d^2 := h3.trans h4
    _ ≤ (1 - β) * (q^2 * (m - m^2) + d^2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- the numbers of Case B -/
theorem numB {β H e : ℝ} (hβ : 0.28 ≤ β) (hH0 : 0 < H) (hH : H ≤ 0.027) (hα : 20 * H ≤ 1 - β) (he : e ≤ 0.009)
    (he' : e ≤ 0.0155 * (1 - β)) : ∃ C2 C3 : ℝ, 0 ≤ C2 ∧ C2 ≤ 1 ∧ H * (1 - C2) ≤ C2 * (0.75 * β - 2 * H) ^ 2 ∧
      ((0 ≤ C3 ∧ C3 ≤ 1 ∧ 0.25 * (1 - C3) ≤ C3 * (4 * β) ^ 2) ∨ C3 = (1 - β) / (16 * β ^ 2)) ∧ e + C2 + C3 < 1 - β := by
  rcases le_total 0.5 β with h1 | h1
  · refine ⟨0.48 * (1 - β), (1 - β) / (16 * β^2), by linarith, by norm_num at *; linarith, ?_, Or.inr rfl, ?_⟩
    · have h2 : 0.105625 ≤ (0.75 * β - 2 * H) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) (show (0.325:ℝ) ≤ 0.75 * β - 2 * H by norm_num at *; linarith) 2
        norm_num at *; linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 0.48 * (1 - β) by norm_num at *; linarith)
      have h4 : 0 ≤ H * (0.48 * (1 - β)) := mul_nonneg hH0.le (by norm_num at *; linarith)
      norm_num at *; linarith
    · have h2 : (1 - β) / (16 * β^2) ≤ (1 - β) / 4 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num at *; nlinarith)
      norm_num at *; linarith
  -- On [.28,.50] two affine majorants suffice. After clearing
  -- denominators the cubics are positive combinations of 1, x,
  -- x(.22-x) and x²(.22-x), where x = β-.28.
  have hx := sub_nonneg.mpr hβ
  have hy := sub_nonneg.mpr h1
  have hxy := mul_nonneg hx hy
  have hxxy := mul_nonneg (sq_nonneg (β - 0.28)) hy
  let C := 0.528 - 1.45 * (β - 0.28)
  have hc : 0 ≤ C := by unfold C; linarith
  have hc1 : C ≤ 1 := by unfold C; linarith
  refine ⟨C, 0.167 - 0.48 * (β - 0.28), hc, hc1, ?_,
    Or.inl ⟨by linarith, by linarith, ?_⟩, by unfold C; linarith⟩
  · calc H * (1 - C) ≤ 0.027 * (1 - C) := by gcongr
      _ ≤ C * (0.75 * β - 0.054) ^ 2 := by
        unfold C
        linarith only [hx, hxy, hxxy]
      _ ≤ _ := by gcongr <;> linarith
  · linarith only [hx, hxy, hxxy]

section
variable (h : Inv D (l+1) u I V τ) (r : Rate l q) (hi : i ∈ I) (g : Gr V (l+1) u v w)
  (hHpos : 0 < avg V u (mn D I)) (hx : ∀ i ∈ I, avg V u (ms D i) ≤ 0.30)
  (hβ : 0.28 ≤ ld V u (mn D I))
include h r hi g hHpos hx hβ

/-- the three failures -/
theorem Inv.failB :
    avg (V.erase v) (u-1) (fun P => ∑ j ∈ I.erase i, ind (0.60 < avg (V \ insert v P) u (ms D j)) +
      ind (avg V u (mn D I) - ld V u (mn D I) / 4 * q < avg (V \ insert v P) u (mn D (I.erase i))) +
      ind (ld V u (mn D I) + 5 * ld V u (mn D I) * q < ld (V \ insert v P) u (mn D (I.erase i))))
      < 1 - ld V u (mn D I) := by
  have hbig := g.big; have hu := g.hu; have hc1 := g.card1
  set U := V.erase v with hU
  set H := avg V u (mn D I) with hH
  set β := ld V u (mn D I) with hβd
  have hq := r.q0; have hqs := r.q_small; have hlR := r.lR
  have ecast : (((l+1:ℕ):ℝ)) - 1 = l := by push_cast; ring
  have hH1 := h.mean_lt r
  rw [← hH] at hH1
  have h20 := h.twenty
  rw [← hH, ← hβd] at h20
  have hβ0 : 0 < β := by norm_num at *; linarith
  have eU : avg U u (mn D I) = H + (H - β) * q := by
    have := g.mean_without (mn D I)
    rw [ecast] at this
    rw [this, r.hq]; ring
  set e1 := ((1 + q) * H * q) / 0.30 ^ 2 with he1
  have he1a : e1 ≤ 0.31 * H := by
    rw [he1, div_le_iff₀ (by norm_num)]
    have : (1 + q) * q ≤ 0.0278 := by nlinarith
    have := mul_le_mul_of_nonneg_right this hHpos.le
    norm_num at *; linarith
  obtain ⟨C2, C3, c1, c2, c3, c4, c5⟩ := numB (e := e1) hβ hHpos hH1 h20 (by norm_num at *; linarith) (by norm_num at *; linarith)
  -- 1
  have b2 : avg U (u-1) (fun P => ∑ j ∈ I.erase i, ind (0.60 < avg (V \ insert v P) u (ms D j))) ≤ e1 := by
    rw [avg_sum]
    have h1 : ∀ j ∈ I.erase i, avg U (u-1) (fun P => ind (0.60 < avg (V \ insert v P) u (ms D j))) ≤
        (q ^ 2 / 0.30 ^ 2) * avg V u (ms D j) := by
      intro j hj
      have hjI := mem_of_mem_erase hj
      have hle := g.mean_le (h.inc j hjI)
      have hxj := hx j hjI
      have hc := cheb (V := U) (A := fun P => 0.60 < avg (V \ insert v P) u (ms D j)) (t := 0.30) (by norm_num)
        (fun P _ _ hA => ?_) (dev1 r g (F := ms D j) (ms_bounds j))
      · refine hc.trans ?_
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (avg U u (ms D j))]) (sq_nonneg q)
      · refine le_trans ?_ (le_abs_self _)
        norm_num at *; linarith
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, sum_erase_mn r hi h.hI, avg_mn_erase r hi h.hI, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hx0 : 0 ≤ avg V u (ms D i) := mean_nonneg i
    have e : q ^ 2 * (l * (H + q * (H - avg V u (ms D i)))) = q * (H + q * (H - avg V u (ms D i))) := by
      linear_combination q * (H + q * (H - avg V u (ms D i))) * r.lq
    rw [e]
    nlinarith [mul_nonneg (mul_nonneg hq.le hq.le) hx0]
  -- 2
  have m3 : avg U u (mn D (I.erase i)) ≤ H - (β - 2 * H) * q := by
    rw [avg_mn_erase r hi h.hI, eU]
    have hx0 : 0 ≤ avg U u (ms D i) := mean_nonneg i
    have h1 := mul_nonneg hq.le hx0
    have h2 : (H - β) * (q * q) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num at *; linarith) (by positivity)
    nlinarith
  have b3 : avg U (u-1) (fun P => ind (H - β / 4 * q < avg (V \ insert v P) u (mn D (I.erase i)))) ≤ C2 := by
    set m := avg U u (mn D (I.erase i)) with hm
    have hm0 : 0 ≤ m := mn_avg0
    have hT : 0 < 0.75 * β - 2 * H := by norm_num at *; linarith
    have hTq := mul_pos hT hq
    have ht : (0.75 * β - 2 * H) * q ≤ H - β / 4 * q - m := by norm_num at *; linarith
    have hmH : m ≤ H := by
      have : 0 ≤ (β - 2 * H) * q := mul_nonneg (by norm_num at *; linarith) hq.le
      linarith
    have hS : avg U (u-1) (fun P => (avg (V \ insert v P) u (mn D (I.erase i)) - m)^2) ≤ q^2 * H :=
      (dev1 r g (F := mn D (I.erase i)) mn_bounds).trans
        (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg m]) (sq_nonneg q))
    have hmean : avg U (u-1) (fun P => avg (V \ insert v P) u (mn D (I.erase i))) = m := by
      simp only [g.sd]; exact avg_disj (V := U) (a := u) (b := u-1) (by omega) _
    refine (cantelli (V := U) (b := u-1) (t := H - β / 4 * q - m) (by omega) hmean (by linarith) (fun P _ _ hA => by linarith) hS).trans ?_
    refine frac_le (by positivity) (by linarith) ?_
    have h5 := pow_le_pow_left₀ hTq.le ht 2
    calc q ^ 2 * H * (1 - C2) = q ^ 2 * (H * (1 - C2)) := by ring
      _ ≤ q ^ 2 * (C2 * (0.75 * β - 2 * H) ^ 2) := mul_le_mul_of_nonneg_left c3 (sq_nonneg q)
      _ = C2 * ((0.75 * β - 2 * H) * q) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 c1
  -- 3
  have b4 : avg U (u-1) (fun P => ind (β + 5 * β * q < ld (V \ insert v P) u (mn D (I.erase i)))) ≤ C3 := by
    simp only [g.sd]
    have hUc : U.card = l * u + (u - 1) := by rw [g.hV] at hc1; have : (l+1)*u = l*u + u := by ring
                                              omega
    have hinc : Inc V (mn D (I.erase i)) := mn_inc fun j hj => h.inc j (mem_of_mem_erase hj)
    have hx1 : ld U u (mn D (I.erase i)) ≤ β + β * q := by
      have h1 := ld_step (V := V) (F := mn D (I.erase i)) hu (by omega) hinc
      rw [g.v_top] at h1
      refine h1.trans ?_
      rw [ld_erase r hi h.hI]
      have h2 : 0 ≤ ld V u (ms D i) := ld_nonneg fun A => ms_nonneg i A
      nlinarith [mul_nonneg hq.le h2]
    rcases c4 with ⟨d0, d1, d2⟩ | d
    · have := last_quarter r hu (F := mn D (I.erase i)) mn_bounds (x := β + β * q) (c := 4 * β) (by linarith) d0 d1 d2
        (Nat.sub_le u 1) hUc (hinc.mono (erase_subset _ _)) hx1
      refine le_trans (le_of_eq (avg_congr fun P _ _ => ?_)) this
      congr 2; ring
    · rcases lt_or_ge (β + 5 * β * q) 1 with h1 | h1
      · rw [d]
        exact last_tail r hu mn_bounds (x := β + β * q) (by nlinarith [mul_pos hβ0 hq])
          (fun m a1 a2 a3 => fracB hβ0 (by linarith) hq a1 a2 a3 h1) (u-1) (Nat.sub_le u 1) U hUc (hinc.mono (erase_subset _ _)) hx1
      · rw [d, avg_congr (g := fun _ => 0) (fun P hP hPc => ind_not (not_lt.mpr (le_trans ?_ h1))), avg_const (by omega)]
        · have : 0 ≤ 1 - β := by linarith
          positivity
        · refine avg_le ?_ fun _ _ _ => mn_le _
          have : (U \ P).card = l * u := by rw [card_sdiff_of_subset hP, hUc, hPc]; omega
          have hne : (U \ P).Nonempty := card_pos.mp (by rw [this]; exact Nat.mul_pos (by have := r.hl; omega) (by omega))
          have h2 := card_erase_of_mem (top_mem hne)
          have : u ≤ l * u := Nat.le_mul_of_pos_left _ (by have := r.hl; omega)
          change u - 1 ≤ ((U \ P).erase (top (U \ P))).card
          rw [h2]; omega
  rw [avg_add, avg_add]
  linarith
end

/-- **Case B** -/
theorem Inv.caseB (h : Inv D (l+1) u I V τ) (r : Rate l q) (g : Gr V (l+1) u v w)
    (hHpos : 0 < avg V u (mn D I)) (hx : ∀ i ∈ I, avg V u (ms D i) ≤ 0.30)
    (hβ : 0.28 ≤ ld V u (mn D I)) :
    ∃ i ∈ I, ∃ P ⊆ V, P.card = u ∧ D i P ∧ ∃ τ', Inv D l u (I.erase i) (V \ P) τ' := by
  have hbig := g.big; have hu := g.hu; have hc1 := g.card1
  set U := V.erase v with hU
  set β := ld V u (mn D I) with hβd
  set H := avg V u (mn D I) with hH
  set B : ι → Finset ℕ → ℝ := fun i P => ∑ j ∈ I.erase i, ind (0.60 < avg (V \ insert v P) u (ms D j)) +
      ind (H - β / 4 * q < avg (V \ insert v P) u (mn D (I.erase i))) +
      ind (β + 5 * β * q < ld (V \ insert v P) u (mn D (I.erase i))) with hB
  have hne : I.Nonempty := card_pos.mp (by rw [h.hI]; omega)
  have hsum : ∑ i ∈ I, avg U (u-1) (B i) < ∑ i ∈ I, avg U (u-1) (fun P => 1 - ms D i (insert v P)) := by
    have h1 : ∑ i ∈ I, avg U (u-1) (fun P => 1 - ms D i (insert v P)) = ∑ _i ∈ I, (1 - β) := by
      have e1 : ∀ i ∈ I, avg U (u-1) (fun P => 1 - ms D i (insert v P)) = 1 - ld V u (ms D i) := by
        intro i _
        rw [avg_sub, avg_const (by omega), g.ld_eq]
      rw [sum_congr rfl e1, sum_sub_distrib, sum_sub_distrib, hβd, ld_mn, sum_const (_ / _), nsmul_eq_mul,
        mul_div_cancel₀]
      exact_mod_cast (card_pos.mpr hne).ne'
    rw [h1]
    exact sum_lt_sum_of_nonempty hne fun i hi => h.failB r hi g hHpos hx hβ
  obtain ⟨i, hi, h1⟩ := exists_lt_of_sum_lt hsum
  obtain ⟨P, hP, hPc, h2⟩ := exists_pos (V := U) (a := u-1) (f := fun P => 1 - ms D i (insert v P) - B i P)
    (by rw [avg_sub]; linarith)
  have n2 : ∀ j ∈ I.erase i, 0 ≤ ind (0.60 < avg (V \ insert v P) u (ms D j)) := fun j _ => ind_nonneg _
  have n2' := sum_nonneg n2
  have n3 := ind_nonneg (H - β / 4 * q < avg (V \ insert v P) u (mn D (I.erase i)))
  have n4 := ind_nonneg (β + 5 * β * q < ld (V \ insert v P) u (mn D (I.erase i)))
  have n5 := ms_nonneg (D := D) i (insert v P)
  simp only [hB] at h2
  have c0 : D i (insert v P) := ms_lt (by linarith)
  have c2 : ∀ j ∈ I.erase i, avg (V \ insert v P) u (ms D j) ≤ 0.60 := by
    intro j hj
    by_contra hn
    have := single_le_sum (f := fun j => ind (0.60 < avg (V \ insert v P) u (ms D j))) n2 hj
    rw [ind_of (not_le.mp hn)] at this
    linarith
  have c3 : avg (V \ insert v P) u (mn D (I.erase i)) ≤ H - β / 4 * q := by
    by_contra hn; rw [ind_of (not_le.mp hn)] at h2; linarith
  have c4 : ld (V \ insert v P) u (mn D (I.erase i)) ≤ β + 5 * β * q := by
    by_contra hn; rw [ind_of (not_le.mp hn)] at h2; linarith
  have hq := r.q0
  have h20 := h.twenty
  have hβq : 0 ≤ β * q := mul_nonneg (by norm_num at *; linarith) hq.le
  refine h.reset r hi (insert_subset g.v_mem (hP.trans (erase_subset _ _))) ?_ c0 c2
    (by nlinarith [sq_nonneg q]) (by linarith)
  rw [card_insert_of_notMem fun e => (mem_erase.mp (hP e)).1 rfl, hPc]; omega
end Parts

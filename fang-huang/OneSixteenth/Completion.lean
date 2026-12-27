module
public import OneSixteenth.LargeCoord
public import OneSixteenth.OffLocal
public import OneSixteenth.LargeCoord.Split

@[expose] public section


/-! The completion estimate: a family of density one eighth, not
necessarily down-closed, that holds at most `(15/16 + a)` of every codimension-three subcube with
`a ≤ 12/1000` has first-level weight at most `2.946`.

Proof. By the one-eighth first-level bound (`first_level`, applied to the coefficient vector itself)
`3 - W₁ ≥ G := .135(1 + ∏ cos πaᵢ) - (4/π) ∏ cos(πaᵢ/2)`, with `aᵢ = |Ĝ({i})|` (cosine is even).
The one-eighth case analysis `products` then leaves only three coordinates `Q` with
`∑_{i∈Q} aᵢ ≥ 2.9`. The union bound (Estimate 3, first line) puts all but a fraction `≤ .05` of
the family in the subcube fixing the favourable signs on `Q`, against the hypothesis
`15/16 + a ≤ .9495`. Estimate 3's tail bound is not needed. -/
namespace FangHuang
open Finset Real
variable {m : ℕ}

namespace CP

theorem abs_coe_le_one (G : Finset (Vertex m)) (s : Finset (Fin m)) : |coe G s| ≤ 1 := by
  unfold coe
  rw [abs_div, Nat.abs_cast]
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  calc _ ≤ ∑ x ∈ G, |chi s x| := abs_sum_le_sum_abs _ _
    _ = ∑ _x ∈ G, (1 : ℝ) := sum_congr rfl fun x _ => abs_chi s x
    _ = _ := by simp

theorem cos_abs_mul (c x : ℝ) (hc : 0 ≤ c) : cos (c * |x|) = cos (c * x) := by
  rw [show c * |x| = |c * x| by rw [abs_mul, abs_of_nonneg hc], cos_abs]

theorem three_le (G : Finset (Vertex m)) (hG : (2:ℝ)^m = 8 * G.card) : 3 ≤ m := by
  have h : 2^m = 8 * G.card := by exact_mod_cast hG
  by_contra hm
  push Not at hm
  interval_cases m <;> omega

theorem ft_eq_coe8 (G : Finset (Vertex m)) (hG : (2:ℝ)^m = 8 * G.card) (S) :
    ft (ind 8 G) S = coe G S := by
  have : (0:ℝ) < G.card := by have : (0:ℝ) < 2^m := by positivity
                              linarith
  rw [ft_ind, coe, hG, mul_div_mul_left _ _ (by norm_num : (8:ℝ) ≠ 0)]

/-- Union bound for three favourable signs. -/
theorem union_bound (G : Finset (Vertex m)) (hG0 : 0 < G.card) (Q : Finset (Fin m)) (hQ : Q.card = 3) :
    (∑ i ∈ Q, |coe G {i}|) * G.card ≤
      G.card + 2 * (G.filter fun x => ∀ i ∈ Q, x i = decide (coe G {i} < 0)).card := by
  set c : Fin m → Bool := fun i => decide (coe G {i} < 0)
  set sg : Fin m → ℝ := fun i => if coe G {i} < 0 then -1 else 1
  have habs (i : Fin m) : |coe G {i}| = sg i * coe G {i} := by
    simp only [sg]; split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; ring
  have term (i : Fin m) (x : Vertex m) : sg i * chi {i} x = if x i = c i then 1 else -1 := by
    rw [chi_single]; simp only [sg, c]
    by_cases h : coe G {i} < 0 <;> cases x i <;> simp [h]
  set C := G.filter fun x => ∀ i ∈ Q, x i = c i
  have pt (x : Vertex m) : ∑ i ∈ Q, sg i * chi {i} x ≤ 1 + 2 * (if ∀ i ∈ Q, x i = c i then 1 else 0) := by
    simp_rw [term]
    split_ifs with h
    · calc _ ≤ ∑ _i ∈ Q, (1:ℝ) := sum_le_sum fun i _ => by split_ifs <;> norm_num
        _ = 3 := by simp [hQ]
        _ = _ := by norm_num
    · push Not at h
      obtain ⟨j, hj, hne⟩ := h
      rw [← add_sum_erase Q _ hj, if_neg hne]
      have : ∑ i ∈ Q.erase j, (if x i = c i then (1:ℝ) else -1) ≤ 2 := by
        calc _ ≤ ∑ _i ∈ Q.erase j, (1:ℝ) := sum_le_sum fun i _ => by split_ifs <;> norm_num
          _ = 2 := by simp [card_erase_of_mem hj, hQ]
      linarith
  have e1 : (∑ i ∈ Q, |coe G {i}|) * G.card = ∑ x ∈ G, ∑ i ∈ Q, sg i * chi {i} x := by
    have h0 : (G.card : ℝ) ≠ 0 := by exact_mod_cast hG0.ne'
    simp_rw [habs, coe, sum_mul, mul_div_assoc', div_mul_cancel₀ _ h0, mul_sum]
    exact sum_comm
  rw [e1]
  calc _ ≤ ∑ x ∈ G, (1 + 2 * (if ∀ i ∈ Q, x i = c i then (1:ℝ) else 0)) := sum_le_sum fun x _ => pt x
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_filter]; simp [C]

theorem prodA_abs (v : Fin m → ℝ) : ∏ i, cos (π * v i / 2) = prodA (fun i => |v i|) := by
  unfold prodA; refine prod_congr rfl fun i _ => ?_
  show cos (π * v i / 2) = cos (π * |v i| / 2)
  rw [show π * |v i| / 2 = |π * v i / 2| by
    rw [abs_div, abs_mul, abs_of_pos pi_pos]; norm_num, cos_abs]

theorem prodB_abs (v : Fin m → ℝ) : ∏ i, cos (π * v i) = prodB (fun i => |v i|) := by
  unfold prodB; refine prod_congr rfl fun i _ => ?_
  show cos (π * v i) = cos (π * |v i|)
  rw [show π * |v i| = |π * v i| by rw [abs_mul, abs_of_pos pi_pos], cos_abs]

/-- `W₁ ≤ 3` without down-closure (as `first_le_three`, through absolute values). -/
theorem le_three (G : Finset (Vertex m)) (hG : (2:ℝ)^m = 8 * G.card) :
    ∑ i, coe G {i} ^ 2 ≤ 3 := by
  by_contra hcon
  push Not at hcon
  set W := ∑ i, coe G {i}^2 with hW
  have hW0 : 0 < W := by linarith
  let l := √(3/W)
  have l0 : 0 ≤ l := Real.sqrt_nonneg _
  have l2 : l^2 * W = 3 := by rw [Real.sq_sqrt (by positivity)]; field_simp
  have l1 : l ≤ 1 := Real.sqrt_le_one.mpr (by rw [div_le_one hW0]; exact hcon.le)
  let b : Fin m → ℝ := fun i => l * coe G {i}
  have hb : ∑ i, b i^2 = 3 := by
    rw [← l2, hW, mul_sum]; exact sum_congr rfl fun i _ => by simp only [b]; ring
  have hb' : ∑ i, |b i|^2 = 3 := by simp_rw [sq_abs]; exact hb
  have h := first_level G hG b
  have e : ∑ i, b i * coe G {i} = l * W := by
    rw [hW, mul_sum]; exact sum_congr rfl fun i _ => by simp only [b]; ring
  have g := (products (fun i => |b i|) (fun i => abs_nonneg _)
    (fun i => by
      simp only [b, abs_mul, abs_of_nonneg l0]
      exact (mul_le_of_le_one_left (abs_nonneg _) l1).trans (abs_coe_le_one G _)) 3 _ hb'.symm
    (by norm_num) le_rfl rfl).1
  rw [prodA_abs, prodB_abs, e, hb] at h
  have t := tau_nonneg G hG
  have : l * W ≤ 3 := by linarith
  have : (l*W)^2 = 3 * W := by rw [← l2]; ring
  nlinarith [mul_nonneg l0 hW0.le]

end CP

open CP in
/-- The completion estimate `W₁(G) ≤ 2.946`. -/
theorem completion_W1 (G : Finset (Vertex m)) (hG : (2:ℝ)^m = 8 * G.card) (a : ℝ) (ha : a ≤ 12/1000)
    (hsub : ∀ (Q : Finset (Fin m)) (c : Fin m → Bool), Q.card = 3 →
      ((G.filter fun x => ∀ i ∈ Q, x i = c i).card : ℝ) ≤ (15/16 + a) * 2^(m-3)) :
    ∑ i, ft (ind 8 G) {i} ^ 2 ≤ 2946/1000 := by
  have hm := three_le G hG
  have hc0 : (0:ℝ) < G.card := by have : (0:ℝ) < 2^m := by positivity
                                  linarith
  have hcube : (2:ℝ)^(m-3) = G.card := by
    have : (2:ℝ)^m = 2^(m-3) * 2^3 := by rw [← pow_add]; congr 1; omega
    linarith
  simp_rw [ft_eq_coe8 G hG]
  set W := ∑ i, coe G {i} ^ 2 with hWdef
  by_contra hcon
  push Not at hcon
  set α : Fin m → ℝ := fun i => |coe G {i}|
  have hWα : W = ∑ i, α i ^ 2 := by simp [α, W, sq_abs]
  have W3 : W ≤ 3 := le_three G hG
  have t0 := tau_nonneg G hG
  have fl := first_level G hG (fun i => coe G {i})
  rw [prodA_abs, prodB_abs] at fl
  have e : ∑ i, coe G {i} * coe G {i} = W := by simp [W, sq]
  rw [e, ← hWdef] at fl
  obtain ⟨_, hP⟩ := products α (fun i => abs_nonneg _) (fun i => abs_coe_le_one G _) W
    (27/200 * (1 + prodB α) - 4/π * prodA α) hWα (by linarith) W3 rfl
  set Gv := 27/200 * (1 + prodB α) - 4/π * prodA α with hGv
  have hδ : Gv ≤ 3 - W := by rw [hGv]; linarith
  rcases hP with h | h | ⟨hQ, -, h⟩
  · linarith
  · linarith
  rcases h with h | h | h
  · -- three coordinates with `∑ αᵢ ≥ 2.9`: the union bound against the subcube hypothesis
    have u := union_bound G (by exact_mod_cast hc0) (big α) hQ
    have s := hsub (big α) (fun i => decide (coe G {i} < 0)) hQ
    rw [hcube] at s
    have : (29/10 : ℝ) * G.card ≤ (∑ i ∈ big α, |coe G {i}|) * G.card :=
      mul_le_mul_of_nonneg_right (by simp only [α] at h; linarith) hc0.le
    nlinarith
  · linarith
  · linarith

namespace CP

theorem sum_chi_single (j : Fin m) : ∑ x : Vertex m, chi {j} x = 0 := by
  have := LC.ft_inv_zero j (fun _ => (1:ℝ)) (fun _ => rfl) (mem_singleton_self j)
  simp only [ft, ex, one_mul] at this
  have h : (2:ℝ)^m ≠ 0 := by positivity
  exact (div_eq_zero_iff.mp this).resolve_right h

/-- Averaging over all `k`-subsets of `M`: some `k`-subset has at least the mean sum. -/
theorem avg_subset {α : Type*} [DecidableEq α] (M : Finset α) (k : ℕ) (hk : k ≤ M.card)
    (φ : α → ℝ) : ∃ A ⊆ M, A.card = k ∧ (k:ℝ) * ∑ x ∈ M, φ x ≤ M.card * ∑ x ∈ A, φ x := by
  set S := M.powersetCard k
  have hS : S.Nonempty := powersetCard_nonempty.mpr hk
  have swap : ∑ A ∈ S, ∑ x ∈ A, φ x = ∑ x ∈ M, ∑ _A ∈ S.filter (fun A => x ∈ A), φ x := by
    refine sum_comm' fun A x => ?_
    simp only [mem_filter, S, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h1 h3⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, -⟩; exact ⟨⟨h1, h2⟩, h3⟩
  have key : (M.card : ℝ) * ∑ A ∈ S, ∑ x ∈ A, φ x = k * S.card * ∑ x ∈ M, φ x := by
    rw [swap]
    simp_rw [sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      have : ∀ x ∈ M, (S.filter (fun A => x ∈ A)).card = 0 := fun x _ => by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro A hA
        rw [mem_powersetCard, card_eq_zero] at hA
        rw [hA.2]; exact notMem_empty x
      rw [sum_congr rfl fun x hx => by rw [this x hx]]; simp
    · have cnt : ∀ x ∈ M, (S.filter (fun A => x ∈ A)).card = (M.card - 1).choose (k - 1) := by
        intro x hx
        have := card_filter_powersetCard_subset {x} M k (singleton_subset_iff.mpr hx)
          (by simp; omega)
        simpa [singleton_subset_iff] using this
      rw [sum_congr rfl fun x hx => by rw [cnt x hx], ← mul_sum, ← mul_assoc]
      congr 1
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨N', hN⟩ : ∃ N', M.card = N' + 1 := ⟨M.card - 1, by omega⟩
      have e := Nat.add_one_mul_choose_eq N' k'
      have : S.card = (M.card).choose (k'+1) := card_powersetCard _ _
      rw [this, hN]
      simp only [Nat.add_sub_cancel]
      exact_mod_cast (by rw [e, mul_comm] : (N'+1) * N'.choose k' = (k'+1) * (N'+1).choose (k'+1))
  by_contra hcon
  push Not at hcon
  have lt : ∑ A ∈ S, (M.card : ℝ) * ∑ x ∈ A, φ x < ∑ _A ∈ S, (k:ℝ) * ∑ x ∈ M, φ x :=
    sum_lt_sum_of_nonempty hS fun A hA => by
      rw [mem_powersetCard] at hA
      exact hcon A hA.1 hA.2
  rw [← mul_sum, key, sum_const, nsmul_eq_mul] at lt
  linarith

/-- A large section holds at most `15/16` of any codimension-three subcube, off the local region. -/
theorem sec_cube_le {n : ℕ} (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card)
    (hoff : OffLocal F) (i : Fin n) (hn : 4 ≤ n) (Q : Finset (Fin n)) (c : Fin n → Bool)
    (hQ : Q.card = 3) :
    (((LC.sec F i false).filter fun x => ∀ l ∈ Q, x l = c l).card : ℝ) ≤ 15/16 * 2^(n-3) := by
  set P := (LC.sec F i false).filter fun x => ∀ l ∈ Q, x l = c l
  set u : Vertex n → Vertex n := fun x => Function.update x i false
  have inj (s : Finset (Vertex n)) (t : Bool) (hs : ∀ x ∈ s, x i = t) : Set.InjOn u s := by
    intro x hx y hy hxy
    funext l
    by_cases h : l = i
    · subst h; rw [hs x hx, hs y hy]
    · have := congrFun hxy l
      simpa [u, Function.update_of_ne h] using this
  have hP (x) (hx : x ∈ P) : u x ∈ F ∧ ∀ l ∈ Q, x l = c l := by
    simp only [P, mem_filter, LC.mem_sec] at hx; exact hx
  have h2 : (2:ℝ)^n = 2^(n-3) * 8 := by rw [show (8:ℝ) = 2^3 by norm_num, ← pow_add]; congr 1; omega
  by_cases hi : i ∈ Q
  · have : P.card ≤ F.card := card_le_card_of_injOn u (fun x hx => (hP x hx).1)
      (inj P (c i) fun x hx => (hP x hx).2 i hi)
    have : (P.card : ℝ) ≤ F.card := by exact_mod_cast this
    nlinarith [pow_pos (two_pos (α := ℝ)) (n-3)]
  · set T := F.filter fun x => ∀ l ∈ insert i Q, x l = Function.update c i false l
    have hT : T.card * 16 < 15 * 2^(n-4) := by
      have := hoff (insert i Q) (Function.update c i false) (by rw [card_insert_of_notMem hi, hQ])
      linarith
    have half (t : Bool) : (P.filter fun x => x i = t).card ≤ T.card := by
      refine card_le_card_of_injOn u (fun x hx => ?_) (inj _ t fun x hx => (mem_filter.mp hx).2)
      have hx' := hP x (mem_filter.mp hx).1
      simp only [T, coe_filter, Set.mem_setOf_eq, mem_coe, mem_filter]
      refine ⟨hx'.1, fun l hl => ?_⟩
      rcases mem_insert.mp hl with rfl | hl
      · simp [u]
      · have : l ≠ i := fun h => hi (h ▸ hl)
        simp [u, Function.update_of_ne this, hx'.2 l hl]
    have hsplit := card_filter_add_card_filter_not (s := P) (fun x => x i = true)
    have h1 := half true
    have h0 : (P.filter fun x => ¬ x i = true).card ≤ T.card := by
      have := half false; simpa using this
    have hP2 : P.card * 16 < 15 * 2^(n-3) := by
      have : 2^(n-3) = 2^(n-4) * 2 := by rw [← pow_succ]; congr 1; omega
      omega
    have : (P.card : ℝ) * 16 < 15 * 2^(n-3) := by exact_mod_cast hP2
    linarith

theorem four_le {n : ℕ} (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card) : 4 ≤ n := by
  have h : 2^n = 16 * F.card := by exact_mod_cast hF
  by_contra hm
  push Not at hm
  interval_cases n <;> omega

end CP

open LC CP in
/-- For the large section `g = 8·1_G`, `G = sec F i false`, of a family of
density `1/16` off the local region, with `a = (1-b)/2 ≤ .012`, `W₁(g) ≤ 2.946(1 + a/7)²`.
The completion adds a best `a·2^(n-3)`-subset of the missing vertices (averaging over all subsets
of that size), then Cauchy–Schwarz replaces Jensen. Neither down-closure nor `b ≥ 3/4` is used. -/
theorem section_W1_completion {n : ℕ} (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card)
    (hoff : OffLocal F) (i : Fin n) (ha : (1 - coe F {i})/2 ≤ 12/1000) :
    ∑ j, ft (ind 8 (sec F i false)) {j} ^ 2 ≤ 2946/1000 * (1 + (1 - coe F {i})/2/7)^2 := by
  have hn := four_le F hF
  set b := coe F {i}
  set a := (1 - b)/2 with hadef
  set G := sec F i false
  have b1 : b ≤ 1 := coe_le_one F {i}
  have a0 : 0 ≤ a := by rw [hadef]; linarith
  set K : ℕ := 2^(n-3)
  have hK : (2:ℝ)^n = 8 * K := by
    simp only [K]; push_cast
    rw [show (8:ℝ) = 2^3 by norm_num, ← pow_add]; congr 1; omega
  have hK0 : (0:ℝ) < K := by simp only [K]; positivity
  have mg := mean_g F hF i
  rw [ex_ind] at mg
  have hGK : (G.card : ℝ) = (1 - a) * K := by
    rw [hK] at mg; field_simp at mg; rw [hadef]; linarith
  have hGleK : G.card ≤ K := by
    have : (G.card : ℝ) ≤ K := by rw [hGK]; nlinarith
    exact_mod_cast this
  set M : Finset (Vertex n) := Gᶜ
  have hMc : (M.card : ℝ) = (7 + a) * K := by
    have : M.card = 2^n - G.card := by simp [M, card_compl]
    have hle : G.card ≤ 2^n := by
      have := card_le_univ G; simpa using this
    rw [this, Nat.cast_sub hle]; push_cast; rw [hK, hGK]; ring
  set k := K - G.card
  have hk : (k : ℝ) = a * K := by simp only [k]; rw [Nat.cast_sub hGleK, hGK]; ring
  have hkM : k ≤ M.card := by
    have : (k:ℝ) ≤ M.card := by rw [hk, hMc]; nlinarith
    exact_mod_cast this
  set φc : Fin n → ℝ := fun j => ft (ind 8 G) {j}
  set φ : Vertex n → ℝ := fun x => ∑ j, φc j * chi {j} x
  obtain ⟨A, hAM, hAk, hAvg⟩ := avg_subset M k hkM φ
  have hdisj : Disjoint G A := by
    rw [disjoint_iff_ne]; intro x hx y hy hxy; subst hxy
    have := hAM hy; simp [M] at this; exact this hx
  set G' := G ∪ A
  have hG'c : (G'.card : ℝ) = K := by
    rw [card_union_of_disjoint hdisj, hAk]; push_cast; rw [hk, hGK]; ring
  have hG' : (2:ℝ)^n = 8 * G'.card := by rw [hG'c, hK]
  have hsub : ∀ (Q : Finset (Fin n)) (c : Fin n → Bool), Q.card = 3 →
      ((G'.filter fun x => ∀ l ∈ Q, x l = c l).card : ℝ) ≤ (15/16 + a) * 2^(n-3) := by
    intro Q c hQ
    have h1 := sec_cube_le F hF hoff i hn Q c hQ
    have h2 : (G'.filter fun x => ∀ l ∈ Q, x l = c l).card ≤
        (G.filter fun x => ∀ l ∈ Q, x l = c l).card + A.card := by
      rw [filter_union]
      exact (card_union_le _ _).trans (Nat.add_le_add_left (card_filter_le _ _) _)
    have h3 : ((G'.filter fun x => ∀ l ∈ Q, x l = c l).card : ℝ) ≤
        (G.filter fun x => ∀ l ∈ Q, x l = c l).card + A.card := by exact_mod_cast h2
    have : (2:ℝ)^(n-3) = K := by simp [K]
    rw [hAk, hk] at h3
    rw [this] at h1 ⊢
    linarith
  have W' := completion_W1 G' hG' a ha hsub
  -- coefficients of the completion
  have hpos : (0:ℝ) < 2^n := by positivity
  have eG' (j : Fin n) : ft (ind 8 G') {j} = φc j + 8 * (∑ x ∈ A, chi {j} x) / 2^n := by
    simp only [φc]; rw [ft_ind, ft_ind, sum_union hdisj]; ring
  set W := ∑ j, φc j ^ 2 with hW
  have sG : ∑ x ∈ G, φ x = 2^n / 8 * W := by
    simp only [φ]; rw [sum_comm, hW, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum]
    have : φc j = 8 * (∑ x ∈ G, chi {j} x) / 2^n := by simp only [φc]; rw [ft_ind]
    rw [this]; field_simp
  have sU : ∑ x, φ x = 0 := by
    simp only [φ]; rw [sum_comm]
    exact sum_eq_zero fun j _ => by rw [← mul_sum, sum_chi_single, mul_zero]
  have sM : ∑ x ∈ M, φ x = -(2^n / 8 * W) := by
    have := sum_add_sum_compl G φ
    rw [sU, sG] at this; simp only [M]; linarith
  have sA : ∑ j, φc j * (8 * (∑ x ∈ A, chi {j} x) / 2^n) = 8 / 2^n * ∑ x ∈ A, φ x := by
    simp only [φ]; rw [sum_comm (s := A), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum]; ring
  set v := ∑ j, φc j * ft (ind 8 G') {j}
  have hv : v = W + 8 / 2^n * ∑ x ∈ A, φ x := by
    simp only [v]; simp_rw [eG', mul_add]; rw [sum_add_distrib, sA, hW]; simp [sq]
  rw [sM, hk, hMc] at hAvg
  set L := ∑ x ∈ A, φ x
  have hL : -(a * W) * (2^n/8) ≤ (7 + a) * L := by
    have h' : (K:ℝ) * (-(a * W) * (2^n/8)) ≤ K * ((7 + a) * L) := by linarith [hAvg]
    exact le_of_mul_le_mul_left h' hK0
  have h8 : -(a*W) ≤ 8 / 2^n * ((7+a) * L) := by
    have := mul_le_mul_of_nonneg_left hL (by positivity : (0:ℝ) ≤ 8/2^n)
    have e : 8 / 2^n * (-(a * W) * (2^n/8)) = -(a*W) := by
      have : (2:ℝ)^n ≠ 0 := hpos.ne'
      field_simp
    linarith
  have hv2 : 7 * W ≤ (7 + a) * v := by
    have : (7+a)*(W + 8/2^n*L) = 7*W + a*W + 8/2^n*((7+a)*L) := by ring
    rw [hv, this]; linarith
  have cs := sum_mul_sq_le_sq_mul_sq univ φc fun j => ft (ind 8 G') {j}
  rw [← hW] at cs
  have W0 : 0 ≤ W := sum_nonneg fun j _ => sq_nonneg _
  change v^2 ≤ W * ∑ j, ft (ind 8 G') {j} ^ 2 at cs
  have key : (7 * W)^2 ≤ ((7+a) * v)^2 := pow_le_pow_left₀ (by positivity) hv2 2
  have c1 := mul_le_mul_of_nonneg_left cs (sq_nonneg (7+a))
  have c2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left W' W0) (sq_nonneg (7+a))
  have key2 : 49 * W * W ≤ (7+a)^2 * (2946/1000) * W := by
    have : ((7+a) * v)^2 = (7+a)^2 * v^2 := by ring
    have : (7 * W)^2 = 49 * W * W := by ring
    have : (7+a)^2 * (W * (2946/1000)) = (7+a)^2 * (2946/1000) * W := by ring
    linarith
  rcases W0.eq_or_lt with h | h
  · rw [← h]; positivity
  · have : 49 * W ≤ (7+a)^2 * (2946/1000) := le_of_mul_le_mul_right key2 h
    change W ≤ _
    have e : (1 + a/7)^2 = (7+a)^2/49 := by ring
    rw [e]; linarith

/-! ## `split.h4` for the nine `g4tab` entries with right end above `977`

With `a = (1-b)/2` the bound on `2W₁(g)` is the convex combination `.55·(√3 bound) + .45·(completion
bound)`; together with identity (2), `W₁(h) ≤ 2a² log(8/a)` and Harris `τ_h ≤ a²` the excess over
`10 + τ/4` is a convex quadratic `P(a)` in `a` once `log(8/a) ≤ log(8/a₂) + a₂/a - 1` (`a ≤ a₂`). The
rational checks are `P(a₁) ≤ 0`, `P(a₂) ≤ 0` (in the kernel), with `log(8/a₂)` bounded by `logUB`. -/

namespace CP

/-- Upper bound for `log(8/a₂)`, `a₂ = (1000-l)/2000`. -/
def hL (l : ℕ) : ℚ := LC.logUB 16000 (1000 - l) 12
def hc0 (G : ℕ) : ℚ := 4 + 33/10 + 45/100 * (2946/500) - 10 + (G:ℚ)/1000
def hc1 (l : ℕ) : ℚ := 4 + 4 * LC.gA l - 44/10 + 45/100 * (2946/500) * (2/7)
def hc2 (l : ℕ) : ℚ := 4 * hL l + 1/2 + 55/100 * (8/3) + 45/100 * (2946/500) / 49
def hP (l G : ℕ) (a : ℚ) : ℚ := hc0 G + hc1 l * a + hc2 l * a^2

def entryHi (e : ℕ × ℕ × ℕ) : Bool :=
  decide (977 ≤ e.1) && decide (e.1 < e.2.1) && decide (e.2.1 ≤ 1000) &&
  decide (0 ≤ LC.logX 16000 (1000 - e.1)) && decide (LC.logX 16000 (1000 - e.1) < 1) &&
  decide (0 ≤ hc2 e.1) &&
  decide (hP e.1 e.2.2 (LC.gA e.2.1) ≤ 0) && decide (hP e.1 e.2.2 (LC.gA e.1) ≤ 0)

theorem g4_check_hi : g4tab.all (fun e => decide (e.2.1 ≤ 977) || entryHi e) = true := by
  decide +kernel

theorem quad_le (a a1 a2 c0 c1 c2 : ℝ) (ha1 : a1 ≤ a) (ha2 : a ≤ a2) (hc2 : 0 ≤ c2)
    (p1 : c0 + c1 * a1 + c2 * a1^2 ≤ 0) (p2 : c0 + c1 * a2 + c2 * a2^2 ≤ 0) :
    c0 + c1 * a + c2 * a^2 ≤ 0 := by
  rcases (ha1.trans ha2).eq_or_lt with h | h
  · have : a = a1 := le_antisymm (h ▸ ha2) ha1
    subst this; exact p1
  · have k : (a2 - a1) * (c0 + c1 * a + c2 * a^2) ≤ 0 := by
      have e : (a2 - a1) * (c0 + c1 * a + c2 * a^2) = (a2 - a) * (c0 + c1 * a1 + c2 * a1^2) +
          (a - a1) * (c0 + c1 * a2 + c2 * a2^2) - c2 * (a - a1) * (a2 - a) * (a2 - a1) := by ring
      rw [e]
      have q1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha2) p1
      have q2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha1) p2
      have q3 : 0 ≤ c2 * (a - a1) * (a2 - a) * (a2 - a1) :=
        mul_nonneg (mul_nonneg (mul_nonneg hc2 (sub_nonneg.mpr ha1)) (sub_nonneg.mpr ha2))
          (sub_nonneg.mpr h.le)
      linarith
    by_contra hc
    push Not at hc
    have := mul_pos (sub_pos.mpr h) hc
    linarith

/-- `W₁(h) ≤ 2(a² L + a a₂ - a²)` for `h = 8·1_H` of mean `a ≤ a₂`, `log(8/a₂) ≤ L`. -/
theorem small_section {n : ℕ} (H : Finset (Vertex n)) (a a2 L : ℝ) (ha : ex (ind 8 H) = a)
    (ha2 : a ≤ a2) (hL : Real.log (8 / a2) ≤ L) :
    ∑ j, ft (ind 8 H) {j} ^ 2 ≤ 2 * (a^2 * L + a * a2 - a^2) := by
  have a0 : 0 ≤ a := ha ▸ ex_nonneg (LC.ind_nonneg H)
  rcases a0.eq_or_lt with h | h
  · subst h
    have hc : H.card = 0 := by
      rw [ex_ind] at ha
      have : (H.card : ℝ) = 0 := by
        have p : (0:ℝ) < 2^n := by positivity
        field_simp at ha; linarith
      exact_mod_cast this
    rw [card_eq_zero] at hc
    subst hc
    simp [ft_ind]
  · have fl := LC.first_level_log H (ha ▸ h)
    rw [ha] at fl
    have a2p : 0 < a2 := h.trans_le ha2
    have e : Real.log (8 / a) = Real.log (8 / a2) + Real.log (a2 / a) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    have l1 := Real.log_le_sub_one_of_pos (show 0 < a2 / a by positivity)
    have : a^2 * Real.log (8 / a) ≤ a^2 * L + a * a2 - a^2 := by
      rw [e, mul_add]
      have m1 := mul_le_mul_of_nonneg_left hL (sq_nonneg a)
      have m2 := mul_le_mul_of_nonneg_left l1 (sq_nonneg a)
      have : a^2 * (a2 / a - 1) = a * a2 - a^2 := by field_simp
      linarith
    linarith

end CP

open LC CP in
/-- `alt_split`'s `h4` for the nine `g4tab` entries with right end above `977`, off the local
region (the `.55/.45` combination above). -/
theorem split_h4_high {n : ℕ} (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card)
    (hd : DownClosed F) (hoff : OffLocal F) (i : Fin n) : ∀ e ∈ g4tab, 977 < e.2.1 →
      (e.1 : ℝ)/1000 ≤ coe F {i} → coe F {i} ≤ (e.2.1 : ℝ)/1000 →
      lev F 1 + lev F 2 ≤ 10 - (e.2.2 : ℝ)/1000 + tau F/4 := by
  rintro ⟨l, r, G⟩ he hr hl hu
  dsimp only at hr hl hu ⊢
  have hok := List.all_eq_true.mp g4_check_hi _ he
  simp only [show ¬ r ≤ 977 by omega, decide_false, Bool.false_or] at hok
  unfold entryHi at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨h977, hlr⟩, hr1000⟩, x0⟩, x1⟩, hc2h⟩, p1⟩, p2⟩ := hok
  set b := coe F {i}
  set a := (1 - b)/2 with hadef
  have h977' : (977:ℝ) ≤ l := by exact_mod_cast h977
  have hl1000 : (l:ℝ) ≤ 999 := by exact_mod_cast (show l ≤ 999 by omega)
  have b1 : b ≤ 1 := coe_le_one F {i}
  have a0 : 0 ≤ a := by rw [hadef]; linarith
  have aS : a ≤ 23/2000 := by rw [hadef]; linarith
  -- the sections
  have hG := sec_downClosed F i hd false
  have hH := sec_downClosed F i hd true
  have mg := mean_g F hF i
  have mh := mean_h F hF i
  have I2 := ident_two F hF hd i
  set tg := ex (fun x => ind 8 (sec F i false) x * ind 8 (sec F i false) (anti x))
  set th := ex (fun x => ind 8 (sec F i true) x * ind 8 (sec F i true) (anti x))
  have tg0 : 0 ≤ tg := ex_nonneg fun x => mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _)
  have tg2 := tau_harris _ hG
  have th2 := tau_harris _ hH
  rw [mg] at tg2
  rw [mh] at th2
  have mg' : (1 + b)/2 = 1 - a := by rw [hadef]; ring
  have mh' : (1 - b)/2 = a := rfl
  rw [mg'] at tg2
  rw [mh'] at th2
  have tg1 : tg ≤ 1 := by nlinarith
  have Ag := section_sqrt3_bound _ hG (by rw [mg, mg']; linarith)
  rw [mg, mg'] at Ag
  have Cg := section_W1_completion F hF hoff i (by rw [← hadef]; linarith)
  rw [← hadef] at Cg
  -- the small section
  have hA2 : a ≤ ((gA l : ℚ) : ℝ) := by
    rw [gA]; push_cast; rw [hadef]; linarith
  have hLb : Real.log (8 / ((gA l : ℚ) : ℝ)) ≤ ((hL l : ℚ) : ℝ) := by
    have h := log_le_logUB 16000 (1000 - l) 12 (by norm_num) (by omega) x0 x1
    have e : (8:ℝ) / ((gA l : ℚ) : ℝ) = ((16000:ℕ):ℝ) / ((1000 - l : ℕ) : ℝ) := by
      rw [gA, Nat.cast_sub (by omega)]
      push_cast
      have : (1000:ℝ) - l ≠ 0 := by linarith
      field_simp
      ring
    rw [e]; exact h
  have Hs := small_section (sec F i true) a _ _ (by rw [mh]) hA2 hLb
  -- the quadratic check
  have hA1 : ((gA r : ℚ) : ℝ) ≤ a := by
    rw [gA]; push_cast; rw [hadef]; linarith
  have p1' := (Rat.cast_le (K := ℝ)).mpr p1
  have p2' := (Rat.cast_le (K := ℝ)).mpr p2
  have hc2' := (Rat.cast_le (K := ℝ)).mpr hc2h
  simp only [hP, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_zero] at p1' p2' hc2'
  have Q := quad_le a _ _ _ _ _ hA1 hA2 hc2' p1' p2'
  simp only [hc0, hc1, hc2] at Q
  push_cast at Q
  -- combine
  set Wg := ∑ j, ft (ind 8 (sec F i false)) {j} ^ 2
  set Wh := ∑ j, ft (ind 8 (sec F i true)) {j} ^ 2
  set A2 := ((gA l : ℚ) : ℝ)
  set L2 := ((hL l : ℚ) : ℝ)
  have hb : b = 1 - 2*a := by rw [hadef]; ring
  have eA : (1 + 2 * (1 - a - tg/8))^2/3 = (9 - 12*a - 3/2*tg + 4*a^2 + a*tg + tg^2/16)/3 := by ring
  rw [eA] at Ag
  have eC : (2946/1000:ℝ) * (1 + a/7)^2 = 2946/1000 * (1 + 2*a/7 + a^2/49) := by ring
  rw [eC] at Cg
  have at1 : a * tg ≤ 23/2000 * tg := mul_le_mul_of_nonneg_right aS tg0
  have tt : tg^2 ≤ tg := by rw [sq]; exact mul_le_of_le_one_left tg0 tg1
  change tg ≤ (1-a)^2 at tg2
  change th ≤ a^2 at th2
  rw [show coe F {i} = b from rfl, hb] at I2
  have eb : (1 - 2*a)^2 = 1 - 4*a + 4*a^2 := by ring
  rw [eb] at I2
  linarith only [I2, Ag, Cg, Hs, Q, th2, at1, tt, tg0, a0, aS]

open LC in
/-- `FarAlt` from `h1` and `h1'` alone, for a down-closed family off the local region whose largest
bias is at least `37/100`. -/
theorem farAlt_of_h1 {n : ℕ} (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 16 * F.card)
    (hd : DownClosed F) (hoff : OffLocal F) (i : Fin n) (h0 : ∀ j, coe F {j} ≤ coe F {i})
    (b0 : 37/100 ≤ coe F {i}) (h1 : lev F 1 ≤ 398/100)
    (h1' : n ≤ 12 → 3/4 ≤ coe F {i} → lev F 1 ≤ 397/100) : FarAlt n (lev F) :=
  alt_split_rest F hF hd i h0 b0 h1 h1' (split_h4_high F hF hd hoff i)

/-! ## The large-bias branch of the first-level bound

If `4b² > w` and `w > 3.97` then `a = (1-b)/2 < .00188`. With `w = b² + W₁(g + h)`,
`(x+y)² ≤ (1+ε)x² + (1+1/ε)y²` (`ε = 9/2000`), the completion bound for `g` and
`W₁(h) ≤ 2(a² L + a a₂ - a²)` (`a₂ = .00188`, `L ≥ log(8/a₂)`), the excess is a convex quadratic in
`a`, checked at `a = 0` and `a = a₂`. -/

namespace CP

def tE : ℚ := 9/2000
def tA : ℚ := 188/100000
def tL : ℚ := LC.logUB 200000 47 12
def tc0 : ℚ := 1 + (1 + tE) * (2946/1000) - 397/100
def tc1 : ℚ := -4 + (1 + tE) * (2946/1000) * (2/7) + (1 + 1/tE) * (2 * tA)
def tc2 : ℚ := 4 + (1 + tE) * (2946/1000) / 49 + (1 + 1/tE) * (2 * (tL - 1))

theorem trig_check : (decide (0 ≤ LC.logX 200000 47) && decide (LC.logX 200000 47 < 1) &&
    decide (tc0 ≤ 0) && decide (tc0 + tc1 * tA + tc2 * tA^2 ≤ 0) && decide (0 ≤ tc2)) = true := by
  decide +kernel

open LC in
theorem lev_one_split {n : ℕ} (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card) (i : Fin n) :
    lev F 1 = coe F {i} ^ 2 +
      ∑ j, (ft (ind 8 (sec F i false)) {j} + ft (ind 8 (sec F i true)) {j}) ^ 2 := by
  rw [lev_one]
  have e (j : Fin n) : coe F {j} ^ 2 =
      (ft (ind 8 (sec F i false)) {j} + ft (ind 8 (sec F i true)) {j}) ^ 2 +
      (if j = i then coe F {i} ^ 2 else 0) := by
    by_cases h : j = i
    · subst h
      rw [ft_sec_i, ft_sec_i, if_pos rfl]; ring
    · rw [if_neg h]
      have c := coe_split F hF i {j}
      have f : flipI i {j} = insert i {j} := by
        simp [flipI, Ne.symm h]
      rw [f, ft_inv_zero i _ (ind_sec_inv F i 8 false) (mem_insert_self i _),
        ft_inv_zero i _ (ind_sec_inv F i 8 true) (mem_insert_self i _)] at c
      rw [c]; ring
  rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_ite_eq' univ i]
  simp only [mem_univ, if_true]; ring

end CP

open LC CP in
/-- **The large-bias branch**: off the
local region, if some bias `b = coe F {i}` has `4b² > w`, `w = lev F 1`, then `w ≤ 3.97`.
Down-closure is used only for `b ≥ 0`. -/
theorem trig_large_bias {n : ℕ} (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card)
    (hd : DownClosed F) (hoff : OffLocal F) (i : Fin n) (hb : lev F 1 < 4 * coe F {i} ^ 2) :
    lev F 1 ≤ 397/100 := by
  by_contra hcon
  push Not at hcon
  have hc := trig_check
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨x0, x1⟩, q0⟩, q1⟩, q2⟩ := hc
  set b := coe F {i}
  set a := (1 - b)/2 with hadef
  have b0 : 0 ≤ b := coe_nonneg F hd i
  have b1 : b ≤ 1 := coe_le_one F {i}
  have hb2 : 3970/4000 < b^2 := by linarith
  have hbig : 99624/100000 < b := by
    by_contra h; push Not at h
    nlinarith
  have a0 : 0 ≤ a := by rw [hadef]; linarith
  have aT : a ≤ ((tA:ℚ):ℝ) := by simp only [tA]; push_cast; rw [hadef]; linarith
  have Cg := section_W1_completion F hF hoff i (by rw [← hadef]; simp only [tA] at aT; push_cast at aT; linarith)
  rw [← hadef] at Cg
  have hLb : Real.log (8 / ((tA:ℚ):ℝ)) ≤ ((tL:ℚ):ℝ) := by
    have h := log_le_logUB 200000 47 12 (by norm_num) (by norm_num) x0 x1
    have e : (8:ℝ) / ((tA:ℚ):ℝ) = ((200000:ℕ):ℝ) / ((47:ℕ):ℝ) := by
      simp only [tA]; push_cast; norm_num
    rw [e]; exact h
  have mh := mean_h F hF i
  have Hs := small_section (sec F i true) a _ _ (by rw [mh]) aT hLb
  have W := lev_one_split F hF i
  have hε : ((tE:ℚ):ℝ) = 9/2000 := by simp only [tE]; push_cast; ring
  have pt (j : Fin n) : (ft (ind 8 (sec F i false)) {j} + ft (ind 8 (sec F i true)) {j}) ^ 2 ≤
      (1 + ((tE:ℚ):ℝ)) * ft (ind 8 (sec F i false)) {j} ^ 2 + (1 + 1/((tE:ℚ):ℝ)) * ft (ind 8 (sec F i true)) {j} ^ 2 := by
    rw [hε]
    nlinarith [sq_nonneg (9/2000 * ft (ind 8 (sec F i false)) {j} - ft (ind 8 (sec F i true)) {j})]
  have S := sum_le_sum fun j (_ : j ∈ univ) => pt j
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at S
  have q0' := (Rat.cast_le (K := ℝ)).mpr q0
  have q1' := (Rat.cast_le (K := ℝ)).mpr q1
  have q2' := (Rat.cast_le (K := ℝ)).mpr q2
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_zero] at q0' q1' q2'
  have Q := quad_le a 0 _ _ _ _ a0 aT q2' (by simpa using q0') q1'
  simp only [tc0, tc1, tc2] at Q
  push_cast at Q
  set Wg := ∑ j, ft (ind 8 (sec F i false)) {j} ^ 2
  set Wh := ∑ j, ft (ind 8 (sec F i true)) {j} ^ 2
  have hbb : b = 1 - 2*a := by rw [hadef]; ring
  rw [show coe F {i} = b from rfl, hbb] at W
  have hε0 : 0 ≤ ((tE:ℚ):ℝ) := by rw [hε]; norm_num
  have m1 := mul_le_mul_of_nonneg_left Cg (show 0 ≤ 1 + ((tE:ℚ):ℝ) by linarith)
  have m2 := mul_le_mul_of_nonneg_left Hs (show 0 ≤ 1 + 1/((tE:ℚ):ℝ) by positivity)
  nlinarith [m1, m2, Q, S, W]


end FangHuang

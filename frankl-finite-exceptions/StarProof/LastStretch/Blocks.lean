module

public import StarProof.LastStretch.Mono
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open Finset
namespace StarProofLastStretch
variable {ι : Type*} {V : Finset ℕ} {G G' : Finset ℕ → ℝ}
  {d : ι → ℕ} {g g' : ι → Finset ℕ → ℝ} {l : List ι}

/-- `E[∏ g i (P i) * G(rest)]` for uniform disjoint blocks `P i ⊆ V` with `|P i| = d i` -/
noncomputable def pr (G : Finset ℕ → ℝ) (d : ι → ℕ) (g : ι → Finset ℕ → ℝ) :
    List ι → Finset ℕ → ℝ
  | [], V => G V
  | i :: l, V => avg V (d i) (fun P => g i P * pr G d g l (V \ P))

/-- total size -/
def sz (d : ι → ℕ) (l : List ι) : ℕ := (l.map d).sum
@[simp] theorem sz_cons (i : ι) (l : List ι) : sz d (i :: l) = d i + sz d l := rfl

theorem card_rest {P : Finset ℕ} {a : ℕ} (hP : P ⊆ V) (hc : P.card = a) :
    (V \ P).card = V.card - a := by rw [card_sdiff_of_subset hP, hc]

theorem pr_nonneg (hG : ∀ A, 0 ≤ G A) (hg : ∀ i ∈ l, ∀ A, 0 ≤ g i A) : ∀ V, 0 ≤ pr G d g l V := by
  induction l with
  | nil => intro V; exact hG V
  | cons i l ih =>
    intro V
    exact avg_nonneg fun P _ _ => mul_nonneg (hg i (by simp) P) (ih (fun j hj => hg j (by simp [hj])) _)

theorem pr_mono (hG0 : ∀ A, 0 ≤ G A) (hG : ∀ A, G A ≤ G' A) (hg0 : ∀ i ∈ l, ∀ A, 0 ≤ g i A)
    (hg : ∀ i ∈ l, ∀ A, g i A ≤ g' i A) : ∀ V, pr G d g l V ≤ pr G' d g' l V := by
  induction l with
  | nil => intro V; exact hG V
  | cons i l ih =>
    intro V
    refine avg_mono fun P _ _ => mul_le_mul (hg i (by simp) P)
      (ih (fun j hj => hg0 j (by simp [hj])) (fun j hj => hg j (by simp [hj])) _)
      (pr_nonneg hG0 (fun j hj => hg0 j (by simp [hj])) _) ((hg0 i (by simp) P).trans (hg i (by simp) P))

theorem pr_congr {d' : ι → ℕ} (hd : ∀ i ∈ l, d i = d' i) (hg : ∀ i ∈ l, g i = g' i) :
    pr G d g l = pr G d' g' l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext V
    rw [pr, pr, ih (fun j hj => hd j (by simp [hj])) (fun j hj => hg j (by simp [hj])),
      hd i (by simp), hg i (by simp)]

theorem pr_add (V : Finset ℕ) : pr (fun A => G A + G' A) d g l V = pr G d g l V + pr G' d g l V := by
  induction l generalizing V with
  | nil => rfl
  | cons i l ih =>
    simp only [pr]
    rw [← avg_add]
    exact avg_congr fun P _ _ => by rw [ih]; ring

/-- with trivial weights only the rest matters, and it is uniform -/
theorem pr_one (G : Finset ℕ → ℝ) (d : ι → ℕ) : ∀ (l : List ι) (V : Finset ℕ), sz d l ≤ V.card →
    pr G d (fun _ _ => 1) l V = avg V (V.card - sz d l) G := by
  intro l
  induction l with
  | nil => intro V _; simp [pr, sz, avg_self]
  | cons i l ih =>
    intro V h
    rw [sz_cons] at h
    simp only [pr, one_mul]
    rw [avg_congr (g := fun P => avg (V \ P) (V.card - sz d (i :: l)) G)]
    · exact avg_disj (by rw [sz_cons]; omega) G
    · intro P hP hc
      have := card_rest hP hc
      rw [ih _ (by omega), this, sz_cons, Nat.sub_sub]

/-- removing a further random set does not change the law of the blocks -/
theorem pr_tower (d : ι → ℕ) (g : ι → Finset ℕ → ℝ) : ∀ (l : List ι) (V : Finset ℕ) (b : ℕ),
    sz d l + b ≤ V.card →
    avg V b (fun B => pr (fun _ => 1) d g l (V \ B)) = pr (fun _ => 1) d g l V := by
  intro l
  induction l with
  | nil => intro V b h; simp only [pr]; exact avg_const (by simpa [sz] using h) 1
  | cons i l ih =>
    intro V b h
    rw [sz_cons] at h
    simp only [pr]
    rw [← avg_swap (a := d i) (b := b) (by omega)
      (fun P B => g i P * pr (fun _ => 1) d g l ((V \ B) \ P))]
    refine avg_congr fun P hP hc => ?_
    have := card_rest hP hc
    rw [avg_mul_left, ← ih (V \ P) b (by omega)]
    congr 1
    exact avg_congr fun B _ _ => by rw [sdiff_right_comm]

/-- moving one point of the ground set -/
theorem pr_move {x y : ℕ} : ∀ (l : List ι) (C : Finset ℕ), x ∈ C → y ∉ C → sz d l ≤ C.card →
    (∀ i ∈ l, ∀ A, 0 ≤ g i A) →
    (∀ i ∈ l, ∀ A ⊆ C.erase x, g i (insert x A) ≤ g i (insert y A)) →
    pr (fun _ => 1) d g l C ≤ pr (fun _ => 1) d g l (insert y (C.erase x)) := by
  intro l
  induction l with
  | nil => intros; exact le_rfl
  | cons i l ih =>
    intro C hx hy hs h0 h
    rw [sz_cons] at hs
    have h0' : ∀ j ∈ l, ∀ A, 0 ≤ g j A := fun j hj => h0 j (by simp [hj])
    have hy' : y ∉ C.erase x := fun h => hy (mem_of_mem_erase h)
    set E := C.erase x with hE
    have hxE : x ∉ E := notMem_erase _ _
    have hCE : C = insert x E := (insert_erase hx).symm
    have hcE : E.card + 1 = C.card := card_erase_add_one hx
    have hcE' : (insert y E).card = C.card := by rw [card_insert_of_notMem hy', hcE]
    have hR : ∀ P ⊆ E, x ∉ P ∧ y ∉ P := fun P hP => ⟨fun h => hxE (hP h), fun h => hy' (hP h)⟩
    -- blocks avoiding the point
    have key0 : ∀ P ⊆ E, P.card = d i →
        g i P * pr (fun _ => 1) d g l (C \ P) ≤ g i P * pr (fun _ => 1) d g l (insert y E \ P) := by
      intro P hP hPc
      obtain ⟨p1, p2⟩ := hR P hP
      refine mul_le_mul_of_nonneg_left ?_ (h0 i (by simp) P)
      have hxC : x ∈ C \ P := mem_sdiff.mpr ⟨hx, p1⟩
      have e : insert y E \ P = insert y ((C \ P).erase x) := by
        rw [insert_sdiff_of_notMem _ p2, erase_sdiff_comm]
      rw [e]
      refine ih (C \ P) hxC (fun h => hy (mem_sdiff.mp h).1) ?_ h0' fun j hj A hA => ?_
      · have := card_rest (hP.trans (erase_subset _ _)) hPc; omega
      · exact h j (by simp [hj]) A (hA.trans (erase_subset_erase _ sdiff_subset))
    simp only [pr]
    rcases hdi : d i with _ | a
    · simp only [avg_zero]
      exact key0 ∅ (empty_subset _) (by simp [hdi])
    · rw [hdi] at key0
      rw [avg_split hx (by omega), avg_split (mem_insert_self y E) (by omega), hcE', erase_insert hy']
      rw [← hE]
      have h1 : avg E a (fun A => g i (insert x A) * pr (fun _ => 1) d g l (C \ insert x A)) ≤
          avg E a (fun A => g i (insert y A) * pr (fun _ => 1) d g l (insert y E \ insert y A)) := by
        refine avg_mono fun P hP _ => ?_
        obtain ⟨p1, p2⟩ := hR P hP
        have e1 : C \ insert x P = E \ P := by
          rw [hCE, insert_sdiff_insert, sdiff_insert_of_notMem hxE]
        have e2 : insert y E \ insert y P = E \ P := by
          rw [insert_sdiff_insert, sdiff_insert_of_notMem hy']
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right (h i (by simp) P hP)
          (pr_nonneg (fun _ => zero_le_one) h0' _)
      have h2 := avg_mono key0
      have h3 : (0:ℝ) < C.card := by exact_mod_cast (by omega : 0 < C.card)
      have h4 : ((a:ℝ)+1) / C.card ≤ 1 := by
        rw [div_le_one h3]; exact_mod_cast (by omega : a + 1 ≤ C.card)
      have h5 : 0 ≤ 1 - ((a:ℝ)+1) / C.card := by linarith
      exact add_le_add (mul_le_mul_of_nonneg_left h1
        (div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (Nat.cast_nonneg _))) (mul_le_mul_of_nonneg_left h2 h5)

/-- **Lemma 2(a)**, increasing functions -/
theorem pr_le_inc : ∀ (l : List ι) (V : Finset ℕ), sz d l ≤ V.card → (∀ i ∈ l, ∀ A, 0 ≤ g i A) →
    (∀ i ∈ l, Inc V (g i)) →
    pr (fun _ => 1) d g l V ≤ (l.map fun i => avg V (d i) (g i)).prod := by
  intro l
  induction l with
  | nil => intros; simp [pr]
  | cons i l ih =>
    intro V hs h0 h
    rw [sz_cons] at hs
    have h0' : ∀ j ∈ l, ∀ A, 0 ≤ g j A := fun j hj => h0 j (by simp [hj])
    have h' : ∀ j ∈ l, Inc V (g j) := fun j hj => h j (by simp [hj])
    -- replace the rest functional by a version that is only constrained on `d i`-sets
    have hH : ∀ P ⊆ V, P.card = d i → ∀ x ∈ P, ∀ y ∈ V, y ∉ P → x < y →
        pr (fun _ => 1) d g l (V \ insert y (P.erase x)) ≤ pr (fun _ => 1) d g l (V \ P) := by
      intro P hP hc x hx y hy hyP hxy
      have hPc : (insert y (P.erase x)).card = d i := by
        rw [card_insert_of_notMem fun h => hyP (mem_of_mem_erase h), card_erase_add_one hx, hc]
      have hPV : insert y (P.erase x) ⊆ V := insert_subset hy ((erase_subset _ _).trans hP)
      have hxn : x ∉ insert y (P.erase x) := by
        rw [mem_insert]; exact fun h => h.elim hxy.ne (notMem_erase _ _)
      have e : V \ P = insert y ((V \ insert y (P.erase x)).erase x) := by
        ext z
        simp only [mem_sdiff, mem_insert, mem_erase]
        by_cases hzy : z = y
        · subst hzy; simp [hy, hyP]
        · by_cases hzx : z = x
          · subst hzx; simp [hx, hzy]
          · simp [hzy, hzx]
      rw [e]
      refine pr_move l _ (mem_sdiff.mpr ⟨hP hx, hxn⟩) (fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _))
        ?_ h0' fun j hj A hA => ?_
      · rw [card_rest hPV hPc]; omega
      · have hxA : x ∉ A := fun h => (mem_erase.mp (hA h)).1 rfl
        have hyA : y ∉ A := fun h => (mem_sdiff.mp (mem_of_mem_erase (hA h))).2 (mem_insert_self _ _)
        have := h' j hj (insert x A) (insert_subset (hP hx) (hA.trans ((erase_subset _ _).trans sdiff_subset)))
          x (mem_insert_self _ _) y hy (by rw [mem_insert]; exact fun h => h.elim hxy.ne' hyA) hxy
        rwa [erase_insert hxA] at this
    let H : Finset ℕ → ℝ := fun P => if P.card = d i then - pr (fun _ => 1) d g l (V \ P) else 0
    have hHi : Inc V H := by
      intro P hP x hx y hy hyP hxy
      have hPc : (insert y (P.erase x)).card = P.card := by
        rw [card_insert_of_notMem fun h => hyP (mem_of_mem_erase h), card_erase_add_one hx]
      simp only [H, hPc]
      split_ifs with hc
      · linarith [hH P hP hc x hx y hy hyP hxy]
      · exact le_rfl
    have h1 := association V.card V rfl (d i) (g i) H (by omega) (h i (by simp)) hHi
    have h2 : avg V (d i) H = - pr (fun _ => 1) d g l V := by
      rw [avg_congr (g := fun P => (-1) * pr (fun _ => 1) d g l (V \ P)), avg_mul_left,
        pr_tower d g l V (d i) (by omega)]
      · ring
      · intro P _ hc; simp [H, hc]
    have h3 : avg V (d i) (fun P => g i P * H P) =
        - avg V (d i) (fun P => g i P * pr (fun _ => 1) d g l (V \ P)) := by
      rw [avg_congr (g := fun P => (-1) * (g i P * pr (fun _ => 1) d g l (V \ P))), avg_mul_left]
      · ring
      · intro P _ hc; simp [H, hc]
    rw [h2, h3] at h1
    simp only [pr, List.map_cons, List.prod_cons]
    have h4 := ih V (by omega) h0' h'
    have h5 : 0 ≤ avg V (d i) (g i) := avg_nonneg fun A _ _ => h0 i (by simp) A
    calc _ ≤ avg V (d i) (g i) * pr (fun _ => 1) d g l V := by linarith
      _ ≤ _ := by gcongr

theorem exp_avg_le {a : ℕ} (h : a ≤ V.card) (φ : Finset ℕ → ℝ) :
    Real.exp (avg V a φ) ≤ avg V a (fun A => Real.exp (φ A)) := by
  set m := avg V a φ with hm
  have h1 : avg V a (fun A => Real.exp m * (1 - m) + Real.exp m * φ A) = Real.exp m := by
    rw [avg_add, avg_const h, avg_mul_left, ← hm]; ring
  rw [← h1]
  refine avg_mono fun A _ _ => ?_
  have h2 := Real.add_one_le_exp (φ A - m)
  have h3 : Real.exp (φ A) = Real.exp m * Real.exp (φ A - m) := by rw [← Real.exp_add]; ring_nf
  rw [h3]
  have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos m).le
  linarith

/-- the Jensen step of **Corollary 2.1** -/
theorem jensen (φ : ι → Finset ℕ → ℝ) : ∀ (l : List ι) (V : Finset ℕ), sz d l ≤ V.card →
    Real.exp ((l.map fun i => avg V (d i) (φ i)).sum) ≤
      pr (fun _ => 1) d (fun i A => Real.exp (φ i A)) l V := by
  intro l
  induction l with
  | nil => intro V _; simp [pr]
  | cons i l ih =>
    intro V hs
    rw [sz_cons] at hs
    simp only [pr, List.map_cons, List.sum_cons]
    have h1 : ∀ l' : List ι, d i + sz d l' ≤ V.card →
        avg V (d i) (fun P => (l'.map fun j => avg (V \ P) (d j) (φ j)).sum) =
        (l'.map fun j => avg V (d j) (φ j)).sum := by
      intro l'
      induction l' with
      | nil => intro h; simp only [List.map_nil, List.sum_nil]; exact avg_const (by omega) 0
      | cons j l' ih' =>
        intro h
        rw [sz_cons] at h
        simp only [List.map_cons, List.sum_cons]
        rw [avg_add, ih' (by omega), avg_disj (by omega)]
    rw [← h1 l hs, ← avg_add]
    refine (exp_avg_le (by omega) _).trans (avg_mono fun P hP hc => ?_)
    rw [Real.exp_add]
    gcongr
    exact ih _ (by rw [card_rest hP hc]; omega)

end StarProofLastStretch

module

public import Joined.One31.Tools

@[expose] public section

/-! Monotonicity of the disjointness operator, linear part and remainder, association for decreasing functions. Copied from
earlier work on this problem (`Part.Last`, `Part.CaseCRow`), there from earlier work on this problem -/
open Finset
namespace One31
open LastStretch hiding Inv dev cheb pot
variable {V U P W : Finset ℕ} {F : Finset ℕ → ℝ} {u l a b v w : ℕ} {q : ℝ}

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

/-- the linear part of `f` -/
noncomputable def part (V : Finset ℕ) (u : ℕ) (f : Finset ℕ → ℝ) (P : Finset ℕ) : ℝ := lin (coef V u f) P
/-- the remainder of `f` after one removal -/
noncomputable def rem (V : Finset ℕ) (u : ℕ) (f : Finset ℕ → ℝ) (P : Finset ℕ) : ℝ := avg (V \ P) u (rest V u f)


section
variable (r : Rate l q) (g : Gr V (l+1) u v w)
include r g

theorem uV : u ≤ V.card := by have := g.big; omega
theorem uV' : u < V.card := by have := g.big; have := g.hu; omega

theorem part_inc (hF : Inc V F) : Inc V (part V u F) := inc_coef g.hu (uV' r g) hF
theorem avg_part : avg V u (part V u F) = 0 := avg_lin (uV r g) (coef_sum g.hu (uV r g) F)
theorem avg_mul_part (f F : Finset ℕ → ℝ) :
    avg V u (fun P => f P * part V u F P) = avg V u (fun P => part V u f P * part V u F P) :=
  avg_mul_lin g.hu (uV' r g) f (coef_sum g.hu (uV r g) F)
theorem part_sq_le : avg V u (fun P => part V u F P ^ 2) ≤ avg V u (fun P => F P ^ 2) := by
  have h := pythagoras g.hu (uV' r g) F
  have h1 : 0 ≤ avg V u (fun A => rest V u F A ^ 2) := avg_nonneg fun _ _ _ => sq_nonneg _
  have h2 := sq_nonneg (avg V u F)
  change _ = _ + avg V u (fun P => part V u F P ^ 2) + _ at h
  linarith
theorem expand (F : Finset ℕ → ℝ) (hP : P ⊆ V) (hc : P.card = u) :
    avg (V \ P) u F = avg V u F - q * part V u F P + rem V u F P := by
  have h := disj_expand g.hu (by have := g.hl; omega) g.hV F hP hc
  have e : (((l+1:ℕ):ℝ)) - 1 = l := by push_cast; ring
  rw [e] at h
  rw [h, r.hq]; unfold part rem; ring
theorem avg_rem : avg V u (rem V u F) = 0 := by
  unfold rem
  rw [avg_disj (by have := g.big; omega)]
  exact (rest_null g.hu (uV' r g) F).1.avg_eq_zero
theorem rem_sq : avg V u (fun P => rem V u F P ^ 2) ≤ q ^ 4 * avg V u (fun P => F P ^ 2) := by
  have h := rest_small g.hu g.hl g.hV F
  have e : (((l+1:ℕ):ℝ)) - 1 = l := by push_cast; ring
  rw [e] at h
  have h1 := mul_le_mul_of_nonneg_left h (by have := r.q0; positivity : 0 ≤ q ^ 4)
  have e2 : q ^ 4 * ((l:ℝ) ^ 4 * avg V u (fun B => avg (V \ B) u (rest V u F) ^ 2)) =
      ((l:ℝ) * q) ^ 4 * avg V u (fun P => rem V u F P ^ 2) := by unfold rem; ring
  rwa [e2, r.lq, one_pow, one_mul] at h1
end

theorem Inc.neg_mul {f g : Finset ℕ → ℝ} (hf0 : ∀ P, 0 ≤ f P) (hg0 : ∀ P, 0 ≤ g P) (hf : Inc V (fun P => -f P))
    (hg : Inc V (fun P => -g P)) : Inc V (fun P => -(f P * g P)) := fun A hA x hx y hy hyA hxy => by
  have h1 := neg_le_neg_iff.mp (hf A hA x hx y hy hyA hxy)
  have h2 := neg_le_neg_iff.mp (hg A hA x hx y hy hyA hxy)
  exact neg_le_neg (mul_le_mul h1 h2 (hg0 _) (hf0 _))

/-- association for a decreasing function -/
theorem assoc_neg (huV : u ≤ V.card) {f g : Finset ℕ → ℝ} (hf : Inc V (fun P => -f P)) (hg : Inc V g) :
    avg V u (fun P => f P * g P) ≤ avg V u f * avg V u g := by
  have h := association _ V rfl u _ _ huV hf hg
  have e1 : avg V u (fun P => -f P) = -1 * avg V u f := by rw [← avg_mul_left]; exact avg_congr fun _ _ _ => by ring
  have e2 : avg V u (fun P => -f P * g P) = -1 * avg V u (fun P => f P * g P) := by
    rw [← avg_mul_left]; exact avg_congr fun _ _ _ => by ring
  rw [e1, e2] at h; linarith

end One31

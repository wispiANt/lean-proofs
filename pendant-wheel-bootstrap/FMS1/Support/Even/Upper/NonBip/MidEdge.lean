module

public import FMS1.Support.Even.Upper.NonBip.Fold
import all FMS1.Support.Even.Upper.NonBip.Fold
public import FMS1.Support.Even.Upper.NonBip.Skip
import all FMS1.Support.Even.Upper.NonBip.Skip

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/NonBip/MidEdge.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Proof of `evn.midedge`: Claim 6.10 (mid-edges) in position form
-/

namespace Cycbp

universe u

namespace MidEdgeAux

variable {V : Type u} {G : SimpleGraph V} {k : ℕ} {u : ℕ → V} {L c : ℕ}

theorem fold_eq (hf : FoldWalk G u L c) {p q : ℕ} (hp : p ≤ L) (hq : q ≤ L) (hne : p ≠ q)
    (e : u p = u q) : p + q = 2 * c + 1 := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hf.sym p q h hq e
  · have := hf.sym q p h hp e.symm; omega

/-- A window inside the left arm. -/
theorem winL (hk : 3 ≤ k) (hf : FoldWalk G u L c) (i : ℕ) {x : ℕ} (hx : x + (k - 1) ^ i ≤ c)
    (hc : c ≤ L) : (proc k G i).Adj (u x) (u (x + (k - 1) ^ i)) := by
  refine adj_skip hk i (p := x) (fun t ht => hf.walk _ (by omega)) (fun s t hs ht e => ?_)
  by_contra hst
  have := fold_eq hf (p := x + s) (q := x + t) (by omega) (by omega) (by omega) e
  omega

/-- A window inside the right arm (it may start at the fold vertex `c`). -/
theorem winR (hk : 3 ≤ k) (hf : FoldWalk G u L c) (i : ℕ) {x : ℕ} (hx : c ≤ x)
    (hxL : x + (k - 1) ^ i ≤ L) : (proc k G i).Adj (u x) (u (x + (k - 1) ^ i)) := by
  have hB : 0 < (k - 1) ^ i := pow_pos (by omega) i
  refine adj_skip hk i (p := x) (fun t ht => hf.walk _ (by omega)) (fun s t hs ht e => ?_)
  by_contra hst
  have := fold_eq hf (p := x + s) (q := x + t) (by omega) (by omega) (by omega) e
  have hcL : c < L := by omega
  have hadj := hf.walk c hcL
  rcases (by omega : (x + s = c ∧ x + t = c + 1) ∨ (x + s = c + 1 ∧ x + t = c)) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at e; exact G.ne_of_adj hadj e
  · rw [h1, h2] at e; exact G.ne_of_adj hadj e.symm

/-- The inductive step: the `k` positions `c - e - J S, ..., c - e - J 0, c + e2 + J 0, ...,
c + e2 + J S`, with `J s = h0 + s * B`, form a `k`-vertex path of `G_i`. -/
theorem step_path (hk : 4 ≤ k) (hf : FoldWalk G u L c) {i : ℕ} {S : ℕ}
    (hkS : k = 2 * S + 2) (h0 e e2 : ℕ) (hee : (e = 0 ∧ e2 = k - 1) ∨ (e = k - 1 ∧ e2 = 0))
    (hi : 1 ≤ i)
    (hroomL : e + (h0 + S * (k - 1) ^ i) ≤ c) (hroomR : c + e2 + (h0 + S * (k - 1) ^ i) ≤ L)
    (hcross : (proc k G i).Adj (u (c - e - h0)) (u (c + e2 + h0))) :
    (proc k G (i + 1)).Adj (u (c - e - (h0 + S * (k - 1) ^ i)))
      (u (c + e2 + (h0 + S * (k - 1) ^ i))) := by
  have hBpos : 0 < (k - 1) ^ i := pow_pos (by omega) i
  have hbB : (k - 1) ∣ (k - 1) ^ i := dvd_pow_self _ (by omega)
  have hwinL := fun x hx hc => winL (k := k) (u := u) (by omega) hf i (x := x) hx hc
  have hwinR := fun x hx hxL => winR (k := k) (u := u) (by omega) hf i (x := x) hx hxL
  generalize (k - 1) ^ i = B at hBpos hbB hroomL hroomR hwinL hwinR ⊢
  set J : ℕ → ℕ := fun s => h0 + s * B with hJ
  have hJsucc : ∀ s, J (s + 1) = J s + B := fun s => by simp only [hJ]; ring
  have hJmono : ∀ s, s ≤ S → J s ≤ J S := fun s hs => by
    simp only [hJ]; have := Nat.mul_le_mul_right B hs; omega
  have hJinj : ∀ s t, J s = J t → s = t := fun s t e => by
    simp only [hJ] at e
    exact Nat.eq_of_mul_eq_mul_right hBpos (by omega)
  have hJdvd : ∀ s t r, J s = J t + r → (k - 1) ∣ r := fun s t r e => by
    simp only [hJ] at e
    have e2 : s * B = t * B + r := by omega
    have h1 : (k - 1) ∣ s * B := Dvd.dvd.mul_left hbB s
    have h2 : (k - 1) ∣ t * B := Dvd.dvd.mul_left hbB t
    rw [e2] at h1
    exact (Nat.dvd_add_right h2).mp h1
  have hJS : J S = h0 + S * B := rfl
  have hJ0 : J 0 = h0 := by simp [hJ]
  rw [← hJS] at hroomL hroomR ⊢
  rw [← hJ0] at hcross
  have hcL : c ≤ L := by omega
  let g : ℕ → ℕ := fun t => if t ≤ S then c - e - J (S - t) else c + e2 + J (t - S - 1)
  have gL : ∀ t, t ≤ S → g t = c - e - J (S - t) := fun t ht => if_pos ht
  have gR : ∀ t, S < t → g t = c + e2 + J (t - S - 1) := fun t ht => if_neg (by omega)
  have hpath : IsPathFn (proc k G i) k (fun t => u (g t)) (u (c - e - J S))
      (u (c + e2 + J S)) :=
    { pos := by omega
      start := by rw [gL 0 (by omega), Nat.sub_zero]
      stop := by
        rw [gR (k - 1) (by omega), show k - 1 - S - 1 = S by omega]
      adj := fun t ht => by
        rcases (by omega : t < S ∨ t = S ∨ S < t) with h | h | h
        · rw [gL t (by omega), gL (t + 1) (by omega)]
          have h1 := hJsucc (S - (t + 1))
          rw [show S - (t + 1) + 1 = S - t by omega] at h1
          have h2 := hJmono (S - t) (by omega)
          have := hwinL (c - e - J (S - t)) (by omega) hcL
          rwa [show c - e - J (S - t) + B = c - e - J (S - (t + 1)) by omega] at this
        · subst h
          rw [gL t le_rfl, gR (t + 1) (by omega), Nat.sub_self,
            show t + 1 - t - 1 = 0 by omega]
          exact hcross
        · rw [gR t h, gR (t + 1) (by omega)]
          have h1 := hJsucc (t - S - 1)
          rw [show t - S - 1 + 1 = t + 1 - S - 1 by omega] at h1
          have h2 := hJmono (t + 1 - S - 1) (by omega)
          have := hwinR (c + e2 + J (t - S - 1)) (by omega) (by omega)
          rwa [show c + e2 + J (t - S - 1) + B = c + e2 + J (t + 1 - S - 1) by omega] at this
      inj := fun t1 t2 h1 h2 eq => by
        by_cases hg : g t1 = g t2
        · rcases (by omega : t1 ≤ S ∨ S < t1) with a1 | a1 <;>
            rcases (by omega : t2 ≤ S ∨ S < t2) with a2 | a2
          · rw [gL t1 a1, gL t2 a2] at hg
            have := hJmono (S - t1) (by omega); have := hJmono (S - t2) (by omega)
            have := hJinj (S - t1) (S - t2) (by omega); omega
          · rw [gL t1 a1, gR t2 a2] at hg
            have := hJmono (S - t1) (by omega); omega
          · rw [gR t1 a1, gL t2 a2] at hg
            have := hJmono (S - t2) (by omega); omega
          · rw [gR t1 a1, gR t2 a2] at hg
            have := hJinj (t1 - S - 1) (t2 - S - 1) (by omega); omega
        · exfalso
          have hb1 : t1 ≤ S → g t1 ≤ L := fun a => by
            rw [gL t1 a]; omega
          have hb2 : t2 ≤ S → g t2 ≤ L := fun a => by
            rw [gL t2 a]; omega
          have hc1 : S < t1 → g t1 ≤ L := fun a => by
            rw [gR t1 a]; have := hJmono (t1 - S - 1) (by omega); omega
          have hc2 : S < t2 → g t2 ≤ L := fun a => by
            rw [gR t2 a]; have := hJmono (t2 - S - 1) (by omega); omega
          have hsum := fold_eq hf (p := g t1) (q := g t2)
            (by by_cases a : t1 ≤ S; exact hb1 a; exact hc1 (by omega))
            (by by_cases a : t2 ≤ S; exact hb2 a; exact hc2 (by omega)) hg eq
          have hk1 : ¬ (k - 1) ∣ (k - 1 - 1) := fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega
          have hk2 : ¬ (k - 1) ∣ (k - 1 + 1) := fun hd => by
            have h3 := (Nat.dvd_add_right (dvd_refl (k - 1))).mp hd
            have := Nat.le_of_dvd (by omega) h3; omega
          have hk3 : ¬ (k - 1) ∣ 1 := fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega
          rcases (by omega : t1 ≤ S ∨ S < t1) with a1 | a1 <;>
            rcases (by omega : t2 ≤ S ∨ S < t2) with a2 | a2
          · rw [gL t1 a1, gL t2 a2] at hsum
            have := hJmono (S - t1) (by omega); have := hJmono (S - t2) (by omega); omega
          · rw [gL t1 a1, gR t2 a2] at hsum
            have := hJmono (S - t1) (by omega); have := hJmono (t2 - S - 1) (by omega)
            rcases hee with ⟨he, he'⟩ | ⟨he, he'⟩
            · exact hk1 (hJdvd (S - t1) (t2 - S - 1) _ (by omega))
            · exact hk2 (hJdvd (t2 - S - 1) (S - t1) _ (by omega))
          · rw [gR t1 a1, gL t2 a2] at hsum
            have := hJmono (S - t2) (by omega); have := hJmono (t1 - S - 1) (by omega)
            rcases hee with ⟨he, he'⟩ | ⟨he, he'⟩
            · exact hk1 (hJdvd (S - t2) (t1 - S - 1) _ (by omega))
            · exact hk2 (hJdvd (t1 - S - 1) (S - t2) _ (by omega))
          · rw [gR t1 a1, gR t2 a2] at hg hsum
            rcases hee with ⟨he, he'⟩ | ⟨he, he'⟩
            · omega
            · rcases (by omega : J (t1 - S - 1) = J (t2 - S - 1) + 1 ∨
                  J (t2 - S - 1) = J (t1 - S - 1) + 1) with d | d
              · exact hk3 (hJdvd _ _ _ d)
              · exact hk3 (hJdvd _ _ _ d) }
  rw [proc_succ]
  refine Or.inr ⟨fun e0 => ?_, hpath.hasKPath⟩
  have := hpath.inj 0 (k - 1) (by omega) (by omega)
    (by rw [gL 0 (by omega), gR (k - 1) (by omega),
      show k - 1 - S - 1 = S by omega]; simpa using e0)
  omega

end MidEdgeAux

open MidEdgeAux in
theorem FoldWalk.midedge {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) {i h : ℕ} (hi : 1 ≤ i)
    (hh : 2 * h + (k - 1) = (k - 1) ^ i) :
    (h ≤ c → c + h + (k - 1) ≤ L → (proc k G i).Adj (u (c - h)) (u (c + h + (k - 1)))) ∧
    (h + (k - 1) ≤ c → c + h ≤ L → (proc k G i).Adj (u (c - h - (k - 1))) (u (c + h))) := by
  obtain ⟨r, hr⟩ := heven
  obtain ⟨S, hS⟩ : ∃ S, k = 2 * S + 2 := ⟨r - 1, by omega⟩
  induction i, hi using Nat.le_induction generalizing h with
  | base =>
    rw [pow_one] at hh
    have h0 : h = 0 := by omega
    subst h0
    refine ⟨fun _ hL => ?_, fun hc hL => ?_⟩
    · have := winR (k := k) (by omega) hf 1 (x := c) le_rfl (by rw [pow_one]; omega)
      rw [pow_one] at this
      simpa using this
    · have := winL (k := k) (by omega) hf 1 (x := c - (k - 1)) (by rw [pow_one]; omega) (by omega)
      rw [pow_one, show c - (k - 1) + (k - 1) = c by omega] at this
      simpa using this
  | succ i hi ih =>
    have hodd : Odd ((k - 1) ^ i) := Odd.pow ⟨S, by omega⟩
    have hge : k - 1 ≤ (k - 1) ^ i := Nat.le_self_pow (by omega) _
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨h', hh'⟩ : ∃ h', 2 * h' + (k - 1) = (k - 1) ^ i := ⟨m - S, by omega⟩
    have hpow : (k - 1) ^ (i + 1) = 2 * (S * (k - 1) ^ i) + (k - 1) ^ i := by
      rw [pow_succ, show k - 1 = 2 * S + 1 by omega]; ring
    have hhe : h = h' + S * (k - 1) ^ i := by omega
    obtain ⟨ihA, ihB⟩ := ih hh'
    subst hhe
    refine ⟨fun hc hL => ?_, fun hc hL => ?_⟩
    · have := step_path hk hf hS h' 0 (k - 1) (Or.inl ⟨rfl, rfl⟩) hi (by omega) (by omega)
        (by
          have := ihA (by omega) (by omega)
          rwa [Nat.sub_zero, show c + (k - 1) + h' = c + h' + (k - 1) by omega])
      rwa [Nat.sub_zero, show c + (k - 1) + (h' + S * (k - 1) ^ i) =
        c + (h' + S * (k - 1) ^ i) + (k - 1) by omega] at this
    · have := step_path hk hf hS h' (k - 1) 0 (Or.inr ⟨rfl, rfl⟩) hi (by omega) (by omega)
        (by
          have := ihB (by omega) (by omega)
          rw [Nat.add_zero]
          rwa [show c - h' - (k - 1) = c - (k - 1) - h' by omega] at this)
      rwa [show c - (k - 1) - (h' + S * (k - 1) ^ i) = c - (h' + S * (k - 1) ^ i) - (k - 1) by
        omega, add_zero] at this

end Cycbp

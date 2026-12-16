module

public import FK.CubeRows
public import FK.CubePrefix

@[expose] public section

open Finset
namespace FK.Cube
open EMC.Cert (κ ρ t d)

private theorem low_bound {M Q : ℝ} {F : Finset (Finset (Fin 22))}
    (ha : EMC.avg (EMC.layer 7 univ) (EMC.ind F) = density 7)
    {c : Fin 22 → ℝ} (he : c = EMC.coeff 7 (EMC.ind F)) (hc : Antitone c)
    (hz : ∑ i, c i = 0) (hw : Q ≤ ∑ i, c i ^ 2)
    {a : ℝ} (hx : c 0 ≤ a) (hl : cap 7 ≤ a) (hu : a ≤ 1/2)
    (hy : c 1 ≤ B (cap 7) a) (h : Low M Q) :
    ∑ i, c i ^ 3 ≤ M * ∑ i, c i ^ 2 := by
  obtain ⟨h₃,h₄⟩ := prefixes ha he
  have h₁ : c 1 ≤ c 0 := hc (by decide)
  have h₂ : c 2 ≤ c 1 := hc (by decide)
  have hd : c 3 ≤ c 2 := hc (by decide)
  rw [show cap 7 = 428/1000 by norm_num [cap]] at hy hl
  obtain ⟨b,hb,hs,hf⟩ := three h₁ h₂ hd hx hl hu hy h₃ h₄ h
  have es : (∑ i, f b (9/100) (c i)) = f b (9/100) (c 0) +
      f b (9/100) (c 1) + f b (9/100) (c 2) := by
    rw [← sum_subset (subset_univ ({0,1,2} : Finset (Fin 22))) (f := fun i => f b (9/100) (c i))]
    · norm_num [sum_insert,add_assoc]
    · intro i _ hi
      simp only [mem_insert,mem_singleton,not_or] at hi
      have hi' : (3 : Fin 22) ≤ i := by omega
      simp [f,max_eq_left (sub_nonpos.mpr ((hc hi').trans hb))]
  have est := estimate hz hw hs
  rw [es] at est
  norm_num only [Nat.cast_ofNat] at est
  linarith only [est,hf]

variable {n k : ℕ}

private theorem cover_bound (hn : n = 3*k+1) (hk : 7 ≤ k)
    {F : Finset (Finset (Fin n))} (ha : EMC.avg (EMC.layer k univ) (EMC.ind F) = density k)
    {c : Fin n → ℝ} (he : c = EMC.coeff k (EMC.ind F)) (hc : Antitone c)
    {M Q : ℝ} (hz : ∑ i, c i = 0) (hw : Q ≤ ∑ i, c i ^ 2)
    {a : ℝ} (hx : c ⟨0,by omega⟩ ≤ a) (hh : cap k ≤ a) (hp : 0 ≤ cap k)
    (hy : c ⟨1,by omega⟩ ≤ B (cap k) a) {l r : ℝ} (cover : Cover k M Q l r)
    (hl : l ≤ a) (hu : a ≤ r) :
    ∑ i, c i ^ 3 ≤ M * ∑ i, c i ^ 2 := by
  induction cover with
  | single hq el er =>
    rw [← hn] at el er
    refine one hp hq hl hu el er hz hw _ hx hh ?_
    intro j hj
    exact (hc (show (⟨1,by omega⟩ : Fin n) ≤ j by change 1 ≤ j.val; have h0 : j.val ≠ 0 := fun e => hj (Fin.ext e); omega)).trans hy
  | @join l u r _ _ ih₁ ih₂ =>
    rcases le_total a u with e|e
    · exact ih₁ hl e
    · exact ih₂ e hu
  | low h7 hr h =>
    subst k
    subst n
    exact low_bound ha he hc hz hw hx hh (hu.trans hr) hy h

theorem bound (hn : n = 3*k+1) (hk : 7 ≤ k)
    {F : Finset (Finset (Fin n))} (ha : EMC.avg (EMC.layer k univ) (EMC.ind F) = density k)
    {c : Fin n → ℝ} (he : c = EMC.coeff k (EMC.ind F)) (hc : Antitone c)
    {l r M m : ℝ} (hr : Cert.row k l r M)
    (hl : Cert.cut k (density k) l ≤ m) (hu : m ≤ Cert.cut k (density k) r)
    (hw : Cert.wLo k (density k) m ≤ κ k * ∑ i, c i ^ 2)
    (hb : κ k * c ⟨0,by omega⟩ ^ 2 ≤ Cert.B1 k (density k) m)
    (hd : c ⟨0,by omega⟩ ≤ coordCap k)
    (hp : (19*c ⟨0,by omega⟩ + 10*c ⟨1,by omega⟩)/29 ≤ cap k) :
    ∑ i, c i ^ 3 ≤ M * ∑ i, c i ^ 2 := by
  obtain ⟨Q,R,hQ,hR,hH,hHR,cover⟩ := checks hr
  have hkr : (7:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0:ℝ) < k := by linarith
  have hκ : 0 < κ k := by unfold κ; positivity
  have ht : 0 ≤ 1 - t k := by
    unfold t d
    have hden : 0 < (k:ℝ)*2-1 := by linarith
    have hden' : 0 < 2*(k:ℝ)-1 := by linarith
    field_simp
    nlinarith
  have hsum : Q ≤ ∑ i, c i ^ 2 := by
    apply le_of_mul_le_mul_left _ hκ
    refine hQ.trans (le_trans ?_ hw)
    unfold Cert.wLo
    gcongr
  let i : Fin n := ⟨0,by omega⟩
  let a := max (c i) (cap k)
  have hR' : a ≤ R := by
    refine max_le ?_ hHR
    rcases hR with hR|hR
    · exact hd.trans hR
    have hB : Cert.B1 k (density k) m ≤ Cert.B1 k (density k) (Cert.cut k (density k) r) := by
      unfold Cert.B1
      have hρ : 0 < ρ k := by unfold ρ; positivity
      have hdens : 0 ≤ density k := by unfold density; positivity
      gcongr
    have e : c i ^ 2 ≤ R^2 := le_of_mul_le_mul_left (hb.trans (hB.trans hR)) hκ
    nlinarith [hH.trans hHR]
  have hz : ∑ j, c j = 0 := by rw [he]; exact EMC.sum_coeff _ _
  have hy : c ⟨1,by omega⟩ ≤ B (cap k) a := by
    change (19*c i + 10*c _) / 29 ≤ cap k at hp
    unfold B a
    rcases le_total (c i) (cap k) with e|e
    · rw [max_eq_right e]
      have h₁ : c ⟨1,by omega⟩ ≤ c i := hc (by change 0 ≤ (1:ℕ); decide)
      linarith
    · rw [max_eq_left e]
      linarith
  exact cover_bound hn hk ha he hc hz hsum (le_max_left _ _) (le_max_right _ _) hH hy
    cover (le_max_right _ _) hR'

end FK.Cube

module

public import OrdinaryDiversity.PolyRealStep
public import OrdinaryDiversity.MachineAssembly

@[expose] public section

namespace FranklWang.Barrier
open Replay
noncomputable section

private def a2 (s e : ℝ) := s*(s-e)
private def a3 (s e : ℝ) := a2 s e*(s-2*e)
private def a4 (s e : ℝ) := a3 s e*(s-3*e)

set_option maxHeartbeats 800000 in
private theorem select {s v e L : ℝ} (he : 0 < e) (hh : e ≤ 1/200)
    (hs : 197/800 ≤ s) (hs' : s ≤ 1/4) (hv : s ≤ v) (hv' : v ≤ 1/2)
    (g : Ggood s e L (muR s e) v) :
    let a := a3 s e/a3 (1-s) e
    let b := a4 s e/a4 (1-s) e
    let μ := muR s e
    let A := a*(a3 (1-v) e/a3 v e)/(1+a*μ)
    let B := b*(a4 (1-v) e/a4 v e)/(1-b*μ)
    max A B * ((1-4*e)/(1-v-2*e))^2 = spectral s e v := by
  have s0 : 0 < s := by linarith
  have s1 : 0 < s-e := by linarith
  have s2 : 0 < s-2*e := by linarith
  have t0 : 0 < 1-s := by linarith
  have t1 : 0 < 1-s-e := by linarith
  have t2 : 0 < 1-s-2*e := by linarith
  have t3 : 0 < 1-s-3*e := by linarith
  have u0 : 0 < 1-v := by linarith
  have u1 : 0 < 1-v-e := by linarith
  have u2 : 0 < 1-v-2*e := by linarith
  have v0 : 0 < v := by linarith
  have v1 : 0 < v-e := by linarith
  have v2 : 0 < v-2*e := by linarith
  have v3 : 0 < v-3*e := by linarith
  have w0 : 0 < 1-4*e := by linarith
  have dp := g.2.2.1
  have t2a : 0 < 1-s-e*2 := by linarith
  have t3a : 0 < 1-s-e*3 := by linarith
  have s2a : 0 < s-e*2 := by linarith
  have u2a : 0 < 1-v-e*2 := by linarith
  have v2a : 0 < v-e*2 := by linarith
  have v3a : 0 < v-e*3 := by linarith
  have w0a : 0 < 1-e*4 := by linarith
  have eq3 : 1 + a3 s e / a3 (1-s) e * muR s e = (1-4*e)/(1-s-2*e) := by
    unfold a3 a2 muR
    field_simp [t2,t3,s2,u2,v2,v3,w0,dp]
    ring
  have eq4 : 1 - a4 s e / a4 (1-s) e * muR s e =
      denom4 s e / ((1-s-2*e)*(1-s-3*e)) := by
    unfold a4 a3 a2 muR
    field_simp [t2,t3,s2,u2,v2,v3,w0,dp]
    unfold denom4
    ring
  dsimp only
  rw [eq3,eq4]
  rw [max_eq_left]
  · unfold a3 a2 spectral
    field_simp [t2,t3,s2,u2,v2,v3,w0,dp]
  unfold a4 a3 a2
  field_simp [t2,t3,s2,u2,v2,v3,w0,dp]
  linarith only [g.2.2.2]

variable {n s t : Nat}

private theorem scale_f {e : ℝ} {x : ℝ} (hs : 4 ≤ s) (h : x = s*e) :
    (f2 s : ℝ)*e^2 = a2 x e ∧ (f3 s : ℝ)*e^3 = a3 x e ∧
    (f4 s : ℝ)*e^4 = a4 x e := by
  unfold a4 a3 a2 f4 f3 f2
  rw [h]
  push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 2 ≤ s),
    Nat.cast_sub (by omega : 3 ≤ s)]
  constructor
  · ring
  constructor <;> ring

private theorem scale_ratios (hs : 4 ≤ s) (ht : 2*s ≤ n) :
    ratio2 n s = muR (pN n s) (eN n) ∧
    (f3 s : ℝ)/f3 (n-s) = a3 (pN n s) (eN n)/a3 (1-pN n s) (eN n) ∧
    (f4 s : ℝ)/f4 (n-s) = a4 (pN n s) (eN n)/a4 (1-pN n s) (eN n) := by
  have pn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : 0 < eN n := by unfold eN; positivity
  have hx : 1-pN n s = ((n-s : Nat) : ℝ)*eN n := by
    unfold pN eN; rw [Nat.cast_sub (by omega : s ≤ n)]; field_simp
  obtain ⟨x,y,z⟩ := scale_f hs (show pN n s = s*eN n from rfl)
  obtain ⟨x',y',z'⟩ := scale_f (by omega) hx
  change _ = a2 _ _ / a2 _ _ ∧ _
  rw [← x,← x',← y,← y',← z,← z',mul_div_mul_right _ _ (pow_ne_zero 2 he.ne'),
    mul_div_mul_right _ _ (pow_ne_zero 3 he.ne'),mul_div_mul_right _ _ (pow_ne_zero 4 he.ne')]
  exact ⟨rfl,rfl,rfl⟩

theorem scale_rate (hn : 200 ≤ n) (hs : n/4 ≤ t) (ht : 2*t ≤ n) {L : ℝ}
    (g : Ggood (sR (n%4) (eN n)) (eN n) L (muR (sR (n%4) (eN n)) (eN n)) (pN n t)) :
    0 < rateDen n (n/4) t ∧
    GR (sR (n%4) (eN n)) (eN n) L (muR (sR (n%4) (eN n)) (eN n)) (pN n t) =
      realRate n (n/4) t L := by
  rw [← pN_start hn] at g ⊢
  have hn' : (200 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have he : 0 < eN n := by unfold eN; positivity
  have hh : eN n ≤ 1/200 := by exact one_div_le_one_div_of_le (by norm_num) hn'
  have init : 197/800 ≤ pN n (n/4) ∧ pN n (n/4) ≤ 1/4 := by
    rw [pN_start hn]
    unfold sR
    have hr' : ((n%4 : Nat) : ℝ) ≤ 3 := by exact_mod_cast (show n%4 ≤ 3 by omega)
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (n%4)]
  have mono : Monotone (pN n) := fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) he.le
  have top : pN n t ≤ 1/2 := by
    apply (mono (by omega : t ≤ n/2)).trans
    rcases pN_end hn with f|f <;> linarith
  have eq := select he hh init.1 init.2 (mono hs) top g
  obtain ⟨u,a,b⟩ := scale_ratios (by omega : 4 ≤ n/4) (by omega : 2*(n/4) ≤ n)
  obtain ⟨v,c,d⟩ := scale_ratios (by omega : 4 ≤ t) ht
  have sc : (((n-4 : Nat) : ℝ)/(n-t-2 : Nat)) = (1-4*eN n)/(1-pN n t-2*eN n) := by
    have en : 1 = (n : ℝ)*eN n := by unfold eN; field_simp
    push_cast [Nat.cast_sub (by omega : 4 ≤ n),Nat.cast_sub (by omega : 2 ≤ n-t),
      Nat.cast_sub (by omega : t ≤ n)]
    unfold pN
    rw [en,← sub_mul,← sub_mul,← sub_mul,mul_div_mul_right _ _ he.ne']
  have spec : spectralSq n (n/4) t = spectral (pN n (n/4)) (eN n) (pN n t) := by
    unfold spectralSq
    dsimp only
    rw [sc,a,b,← inv_div,u]
    have c' := congrArg (fun x : ℝ => x⁻¹) c
    have d' := congrArg (fun x : ℝ => x⁻¹) d
    simp only [inv_div] at c' d'
    rw [inv_div,c',d']
    exact eq
  have den : rateDen n (n/4) t = gden (pN n (n/4)) (eN n) (pN n t) := by
    unfold rateDen gden
    dsimp only
    rw [spec,mul_comm _ (spectral _ _ _)]
    push_cast [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_sub (by omega : t ≤ n),
      Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_sub (by omega : 1 ≤ n/4),
      Nat.cast_sub (by omega : n/4 ≤ n)]
    have en : 1 = (n : ℝ)*eN n := by unfold eN; field_simp
    unfold pN
    congr 1
    · unfold eN; field_simp
    congr 1
    · rw [en,← sub_mul,show (t : ℝ)*eN n-eN n = (t-1)*eN n by ring,
        mul_div_mul_right _ _ he.ne',← en]
    congr 2
    rw [en,← sub_mul,← sub_mul,← sub_mul,show ((n/4 : Nat) : ℝ)*eN n-eN n =
      (((n/4 : Nat) : ℝ)-1)*eN n by ring,mul_div_mul_right _ _ he.ne']
    simp only [div_eq_mul_inv,mul_inv_rev]
    field_simp
    rw [← en]; ring
  refine ⟨den.symm ▸ g.1,?_⟩
  unfold GR gnum realRate
  dsimp only
  rw [u,v,spec,den]
  unfold muR
  congr 2
  · ring
  congr 1
  ring

theorem scale_initial (hn : 200 ≤ n) : LR (n%4) (eN n) = initialReal n := by
  have pn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : 0 < eN n := by unfold eN; positivity
  have e : 1-eN n = ((n-1 : Nat) : ℝ)*eN n := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; unfold eN; field_simp
  have h := (scale_f (by omega : 4 ≤ n-1) e).1
  unfold a2 at h
  rw [show 1-eN n-eN n = 1-2*eN n by ring] at h
  rw [LR,← pN_start hn,← h,initialReal]
  have f := (scale_f (by omega : 4 ≤ n/4)
    (show pN n (n/4) = ((n/4 : Nat) : ℝ)*eN n from rfl)).1
  unfold a2 at f
  rw [← f,mul_div_mul_right _ _ (pow_ne_zero 2 he.ne')]

private theorem edge_pos {i r : Nat} (hi : i < 6) (hr : r < 4) {e : ℝ}
    (he : 0 < e) (hh : e ≤ 1/200) : 0 < edgeR i r e := by
  have x : (r : ℝ) ≤ 3 := by exact_mod_cast (show r ≤ 3 by omega)
  have y := mul_le_mul x hh he.le (by norm_num)
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [edgeR] <;> linarith

theorem continuum_middle (hn : 200 ≤ n)
    (common : ∀ t, n/4 ≤ t → 2*t < n → CommonPoint n t)
    (projection : ∀ G : Family n, uniform G (n/4) → intersecting G → large G (n/4) →
      ∀ t, n/4 ≤ t → 2*t < n → ProjectionData G t)
    (correlation : ∀ G : Family n, uniform G (n/4) → intersecting G → large G (n/4) →
      CorrelationBound G) : middleAssertion n := by
  intro G hu hf hl
  by_contra fail
  have pn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : 0 < eN n := by unfold eN; positivity
  have hh : eN n ≤ 1/200 := by exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have init := large_up hu (by omega) le_rfl (by omega : n/4 ≤ n-1) hl (by omega)
  apply continuum hn (D := fun j => minDel (up G j) j) (B := fun j => wholeDen (up G j) j)
  · apply steps_of_data hn hu hf hl (fun t hs ht => common t hs (by omega))
      (fun t hs ht ⟨T,hT,g⟩ => fail ⟨t,T,hs,by omega,hT,g⟩)
      (fun t hs ht => projection G hu hf hl t hs (by omega))
    intro t i hs ht hi hc lo up L g
    have hr : n%4 < 4 := by omega
    have ht' : 3*n ≤ 8*t := by
      have h := (cut_bounds hi).1.trans hc
      rw [pN,eN,← mul_div_assoc,mul_one,le_div_iff₀ pn] at h
      exact_mod_cast (show 3*(n : ℝ) ≤ 8*t by linarith)
    have r1 := scale_rate hn hs (by omega : 2*t ≤ n) g.1
    have g2 := g.2.1
    rw [← pN_succ] at g2
    have r2 := scale_rate hn (by omega) (by omega : 2*(t+1) ≤ n) g2
    rw [scale_initial hn] at L
    have step := two_layer_growth (by omega) ht' (by omega) init (correlation G hu hf hl)
      (edge_pos hi hr he hh) lo up L r1.1 r2.1
    apply le_trans (le_of_eq _) step
    unfold Rate
    dsimp only
    rw [← pN_succ,r1.2,r2.2,scale_initial hn]
    unfold pN eN
    field_simp
  · rw [scale_initial hn]
    exact minDel_start init (by omega) (by omega)
  · exact minDel_le_whole up_uniform (by omega)
  rw [pN,eN,← mul_div_assoc,mul_one,le_div_iff₀ pn]
  exact wholeDen_ekr hf (by omega) (by omega)

end
end FranklWang.Barrier

namespace FranklWang
open Replay

/-- The finite replay and the continuum induction require the same three
combinatorial and spectral estimates. This reduction includes n = 4k. -/
theorem franklWang_of_estimates {n k : ℕ} {G : Family n}
    (hk : 2 ≤ k) (hn : 4*k ≤ n) (hu : uniform G k) (hf : intersecting G)
    (common : ∀ t, n/4 ≤ t → 2*t < n → CommonPoint n t)
    (projection : ∀ A : Family n, uniform A (n/4) → intersecting A → large A (n/4) →
      ∀ t, n/4 ≤ t → 2*t < n → ProjectionData A t)
    (correlation : ∀ A : Family n, uniform A (n/4) → intersecting A → large A (n/4) →
      CorrelationBound A) : conclusion G k := by
  apply reduce_to_middle hk hn hu hf
  intro h
  rcases lt_or_ge n 200 with small|big
  · exact middle_of_estimates h small common projection correlation
  exact Barrier.continuum_middle big common projection correlation

end FranklWang

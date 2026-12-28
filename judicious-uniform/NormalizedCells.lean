module

public import BoundedKernel

@[expose] public section

open Set TwoColours Finset
noncomputable section
namespace AllColours.Bounded

def Table.scale (T : Table) (c : ℝ) : Table where
  early i j := c*T.early i j
  late t := c*T.late t
  lo := T.lo
  hi := T.hi

lemma Table.rescale {T : Table} {c : ℝ} (K : ℝ) (j t k : ℕ) :
    (T.scale c).residual (c*K) j t k = c*T.residual K j t k := by
  simp only [scale,residual,mul_sub]

lemma Table.accept_scale {T : Table} {G : Mesh} {K c : ℝ}
    (ok : T.Accept G K) (hc : 0 < c) : (T.scale c).Accept G (c*K) := by
  intro i hi j hj ij t ht it
  obtain ⟨hl,h⟩ := ok i hi j hj ij t ht it
  refine ⟨mul_le_mul_of_nonneg_left hl hc.le,?_⟩
  have he := mul_nonpos_of_nonneg_of_nonpos hc.le h
  rw [mul_sum] at he
  refine le_trans (le_of_eq (sum_congr rfl ?_)) he
  intro k _
  rw [Table.rescale]
  simp only [scale,excess,mul_pos_iff_of_pos_left hc,mul_assoc,mul_ite,mul_zero]

namespace Data
variable {r k i : ℕ} {a b d w K : ℝ} (P : Data r a b d w) (R : ℝ → ℝ)

inductive Row (k i : ℕ) (K : ℝ) : Prop where
  | direct (E L : ℝ) (he : 0 ≤ E) (ht : E+L ≤ K)
      (early : ∀ p ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo 0 p, P.early R k i p v ≤ E)
      (late : ∀ p ∈ Ioo (0:ℝ) 1, P.late R k i p ≤ L)
  | cells (G : Mesh) (T : Table) (ok : T.Accept G K)
      (early : ∀ j < G.n, ∀ s ≤ j, ∀ p ∈ Ioo (0:ℝ) 1, G.InCell j p →
        ∀ v ∈ Ioo 0 p, G.InCell s v → P.early R k i p v ≤ T.early s j)
      (late : ∀ t < G.n, ∀ p ∈ Ioo (0:ℝ) 1, G.InCell t p → P.late R k i p ≤ T.late t)
      (lower : ∀ s < G.n, 0 < G.x s → G.x (s+1) < 1 →
        T.lo s ≤ P.clock.corrected (G.x s) - P.clock.corrected (G.x (s+1)))
      (upper : ∀ j < G.n, ∀ t < G.n, ∀ s ≤ j, 0 < T.residual K j t s →
        0 < G.x s ∧ G.x (s+1) < 1 ∧
        P.clock.corrected (G.x s) - P.clock.corrected (G.x (s+1)) ≤ T.hi s)

lemma checked (hk : 1 ≤ k) (hi : k+i ≤ r-1) (row : P.Row R k i K) :
    Checked P.clock P.density k i (Large.rate P.clock (P.rates R) b (k+i-1))
      ((P.rates R).late P.clock b) (2^r*a^r*K) := by
  have hc : 0 < 2^r*a^r := mul_pos (by positivity) (pow_pos P.ha _)
  have early {p v x : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo 0 p)
      (h : P.early R k i p v ≤ x) :
      mult r k i * charge P.clock k (Large.rate P.clock (P.rates R) b (k+i-1)) p v ≤
        2^r*a^r*x*P.density v := by
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hp.2⟩
    rw [P.early_eq R hk hi hp hv']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hc.le) (P.mass.nn v hv')
  cases row with
  | direct E L he ht e l =>
    refine .direct (2^r*a^r*E) (2^r*a^r*L) (mul_nonneg hc.le he)
      (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left ht hc.le)
      (fun p hp v hv => early hp hv (e p hp v hv)) ?_
    intro p hp
    rw [P.late_eq R hk hi hp]
    exact mul_le_mul_of_nonneg_left (l p hp) hc.le
  | cells G T ok e l lower upper =>
    refine .cells G (T.scale (2^r*a^r)) ⟨?_,?_,lower,?_⟩ (Table.accept_scale ok hc)
    · exact fun j hj s hs p hp h v hv h' => early hp hv (e j hj s hs p hp h v hv h')
    · intro t ht p hp h
      rw [P.late_eq R hk hi hp]
      exact mul_le_mul_of_nonneg_left (l t ht p hp h) hc.le
    · intro j hj t ht s hs hz
      rw [Table.rescale,mul_pos_iff_of_pos_left hc] at hz
      exact upper j hj t ht s hs hz

theorem of_rows (nn : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ R p)
    (price : ∀ p ∈ Ioo (0:ℝ) 1, p < P.clock.h p →
      Ceiling (r-1) (p/(1-p)) (1-P.clock.τ p) (R p / P.clock.τ p))
    (cap : ℕ → ℕ → ℝ)
    (rows : ∀ k, 1 ≤ k → k ≤ r-1 → ∀ i ≤ r-1-k, P.Row R k i (cap k i))
    (total : ∀ k, 1 ≤ k → k ≤ r-1 → (∑ i ∈ range (r-1-k+1), cap k i) ≤ 1) :
    UnequalScalar r a b := by
  refine P.scalar R (budget := fun k i => 2^r*a^r*cap k i)
    ⟨nn,price,fun k hk ht i hi => P.checked R hk (by omega) (rows k hk ht i hi),?_⟩
  intro k hk ht
  rw [← mul_sum]
  exact mul_le_of_le_one_right (mul_nonneg (by positivity) (pow_nonneg P.ha.le _)) (total k hk ht)

end Data
end AllColours.Bounded

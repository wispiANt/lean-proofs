module

public import Shen.Structure.Circulation.Patterns
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Finset Staircase
open scoped Classical
variable {r c : ℕ} {A : Board r c} {φ : Fin c → Fin r → ℝ} {g : Fin r → Fin r → ℝ}

/-- Failure of φ u to be a potential for g on an edge cut by u. -/
def defect (A : Board r c) (φ : Fin c → Fin r → ℝ) (g : Fin r → Fin r → ℝ)
    (u : Fin c) (i j : Fin r) : ℝ :=
  if A i u = A j u then 0 else |φ u i - φ u j - g i j|

theorem defect_nonneg (u : Fin c) (i j : Fin r) : 0 ≤ defect A φ g u i j := by
  unfold defect
  split
  · exact le_rfl
  · exact abs_nonneg _

theorem defect_symm (hg : ∀ i j, g j i = -g i j) (u : Fin c) (i j : Fin r) :
    defect A φ g u j i = defect A φ g u i j := by
  unfold defect
  by_cases h : A i u = A j u
  · simp [h]
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h),hg i j,← abs_neg]
    congr 1
    ring

/-- Difference of the potentials of two columns. -/
def gap (φ : Fin c → Fin r → ℝ) (u v : Fin c) (i : Fin r) : ℝ := φ u i - φ v i

/-- The edges from i to R and inside R have defect at most M for all tags in S. -/
structure Small (A : Board r c) (φ : Fin c → Fin r → ℝ) (g : Fin r → Fin r → ℝ)
    (S : Fin c → Prop) (R : Finset (Fin r)) (M : ℝ) (i : Fin r) : Prop where
  row : ∀ u, S u → ∀ l ∈ R, defect A φ g u i l ≤ M
  inner : ∀ u, S u → ∀ l ∈ R, ∀ m ∈ R, defect A φ g u l m ≤ M

variable {S : Fin c → Prop} {R : Finset (Fin r)} {M : ℝ} {i : Fin r}

theorem gap_edge {u v : Fin c} {i j : Fin r} (hu : defect A φ g u i j ≤ M)
    (hv : defect A φ g v i j ≤ M) (cu : A i u ≠ A j u) (cv : A i v ≠ A j v) :
    |gap φ u v i - gap φ u v j| ≤ 2*M := by
  simp only [defect,cu,cv,↓reduceIte] at hu hv
  obtain ⟨a,b⟩ := abs_le.mp hu
  obtain ⟨d,e⟩ := abs_le.mp hv
  unfold gap
  rw [abs_le]
  constructor <;> linarith

theorem Small.of_mem (h : Small A φ g S R M i) {l : Fin r} (hl : l ∈ R) :
    Small A φ g S R M l := ⟨fun u hu m hm => h.inner u hu l hl m hm,h.inner⟩

theorem Small.nonneg (h : Small A φ g S R M i) {u : Fin c} (hu : S u) {l : Fin r} (hl : l ∈ R) :
    0 ≤ M := (defect_nonneg _ _ _).trans (h.row u hu l hl)

theorem Small.edge (h : Small A φ g S R M i) {u v : Fin c} (hu : S u) (hv : S v)
    {l : Fin r} (hl : l ∈ R) (cu : A i u ≠ A l u) (cv : A i v ≠ A l v) :
    |gap φ u v i - gap φ u v l| ≤ 2*M := gap_edge (h.row u hu l hl) (h.row v hv l hl) cu cv

private theorem ne_neg' {p : ℤ} (h : IsSign p) : p ≠ -p := h.ne_neg

/-- Rows in one parity class of u,v have nearly the same gap. -/
theorem Small.class (hs : ∀ i x, IsSign (A i x)) (hg : ∀ i j, g j i = -g i j)
    (h : Small A φ g S R M i) {u v : Fin c} (hu : S u) (hv : S v) (hf : Full A u v R)
    {l : Fin r} (hl : l ∈ R) (hp : A i u = A l u ↔ A i v = A l v) :
    |gap φ u v i - gap φ u v l| ≤ 4*M := by
  have hM := h.nonneg hu hl
  by_cases e : A i u = A l u
  · have e' := hp.mp e
    have neg (z : ℤ) (hz : IsSign z) : IsSign (-z) := by unfold IsSign at *; omega
    obtain ⟨m,hm,a,b⟩ := hf _ _ (neg _ (hs i u)) (neg _ (hs i v))
    have h1 := h.edge hu hv hm (by rw [a]; exact (hs i u).ne_neg) (by rw [b]; exact (hs i v).ne_neg)
    have h2 := (h.of_mem hl).edge hu hv hm (by rw [a,← e]; exact (hs i u).ne_neg)
      (by rw [b,← e']; exact (hs i v).ne_neg)
    rw [abs_le] at *
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
  · have := h.edge hu hv hl e (fun t => e (hp.mpr t))
    linarith

private theorem parity (hs : ∀ i x, IsSign (A i x)) (u v : Fin c) {e₁ e₂ : Fin r}
    (a : A e₁ u = A e₂ u) (b : A e₁ v ≠ A e₂ v) (i : Fin r) :
    (A i u = A e₁ u ↔ A i v = A e₁ v) ∨ (A i u = A e₂ u ↔ A i v = A e₂ v) := by
  rcases hs i u with p|p <;> rcases hs i v with q|q <;> rcases hs e₁ u with s|s <;>
    rcases hs e₁ v with t|t <;> rcases hs e₂ u with w|w <;> rcases hs e₂ v with y|y <;>
    simp_all

/-- Two rows in different classes with nearly equal gap control every row. -/
theorem Small.all (hs : ∀ i x, IsSign (A i x)) (hg : ∀ i j, g j i = -g i j)
    (h : Small A φ g S R M i) {u v : Fin c} (hu : S u) (hv : S v) (hf : Full A u v R)
    {e₁ e₂ : Fin r} (h1 : e₁ ∈ R) (h2 : e₂ ∈ R) (a : A e₁ u = A e₂ u) (b : A e₁ v ≠ A e₂ v)
    {T : ℝ} (ht : |gap φ u v e₁ - gap φ u v e₂| ≤ T) {l : Fin r} (hl : l ∈ R) :
    |gap φ u v i - gap φ u v l| ≤ 8*M + T := by
  have hT := (abs_nonneg _).trans ht
  have near (j : Fin r) (hj : Small A φ g S R M j) :
      |gap φ u v j - gap φ u v e₁| ≤ 4*M ∨ |gap φ u v j - gap φ u v e₂| ≤ 4*M := by
    rcases parity hs u v a b j with q|q
    · exact .inl (hj.class hs hg hu hv hf h1 q)
    · exact .inr (hj.class hs hg hu hv hf h2 q)
  obtain ⟨t1,t2⟩ := abs_le.mp ht
  rcases near i h with p|p <;> rcases near l (h.of_mem hl) with q|q <;>
    obtain ⟨p1,p2⟩ := abs_le.mp p <;> obtain ⟨q1,q2⟩ := abs_le.mp q <;>
    rw [abs_le] <;> constructor <;> linarith

/-- The order-two relation, over the reals: anchor gaps are nearly constant. -/
theorem Small.quad (hs : ∀ i x, IsSign (A i x)) (hg : ∀ i j, g j i = -g i j)
    (h : Small A φ g S R M i) {a b f : Fin c} (ha : S a) (hb : S b) (hf : S f)
    {e₁ e₂ e₃ e₄ : Fin r} (q : Quad A a b f e₁ e₂ e₃ e₄)
    (h1 : e₁ ∈ R) (h2 : e₂ ∈ R) (h3 : e₃ ∈ R) (h4 : e₄ ∈ R) {l : Fin r} (hl : l ∈ R) :
    |gap φ a b i - gap φ a b l| ≤ 14*M := by
  have k1 := abs_le.mp ((h.of_mem h1).edge ha hb h4 q.a14 q.b14)
  have k2 := abs_le.mp ((h.of_mem h2).edge ha hb h3 q.a23 q.b23)
  have k3 := abs_le.mp ((h.of_mem h1).edge hb hf h2 q.b12 q.f12)
  have k4 := abs_le.mp ((h.of_mem h3).edge hb hf h4 q.b34 q.f34)
  have k5 := abs_le.mp ((h.of_mem h1).edge hf ha h3 q.f13 q.a13)
  have k6 := abs_le.mp ((h.of_mem h2).edge hf ha h4 q.f24 q.a24)
  have T : |gap φ a b e₁ - gap φ a b e₂| ≤ 6*M := by
    unfold gap at *
    rw [abs_le]
    constructor <;> linarith [k1.1,k1.2,k2.1,k2.2,k3.1,k3.2,k4.1,k4.2,k5.1,k5.2,k6.1,k6.2]
  have := h.all hs hg ha hb (q.full hs h1 h2 h3 h4) h1 h2 q.a12 q.b12 T hl
  linarith

theorem gap_swap (u v : Fin c) (i j : Fin r) :
    |gap φ v u i - gap φ v u j| = |gap φ u v i - gap φ u v j| := by
  rw [← abs_neg]
  congr 1
  unfold gap
  ring

/-- All rows see nearly the same gap between x and the reference column a. -/
theorem Small.reference (hA : Balanced A) (hg : ∀ i j, g j i = -g i j) {γ : ℝ} (hγ : 0 ≤ γ)
    {x a b f : Fin c} (hr : robust A γ a b f)
    (h : Small A φ g (fun u => u = x ∨ u = a ∨ u = b ∨ u = f) R M i)
    (c₀ : Covers A γ R a b f) (c₁ : Covers A γ R x a b) (c₂ : Covers A γ R x b f)
    (c₃ : Covers A γ R x f a) {l : Fin r} (hl : l ∈ R) :
    |gap φ x a i - gap φ x a l| ≤ 40*M := by
  have hs := hA.signs
  have sx : (fun u => u = x ∨ u = a ∨ u = b ∨ u = f) x := .inl rfl
  have sa : (fun u => u = x ∨ u = a ∨ u = b ∨ u = f) a := .inr (.inl rfl)
  have sb : (fun u => u = x ∨ u = a ∨ u = b ∨ u = f) b := .inr (.inr (.inl rfl))
  have sf : (fun u => u = x ∨ u = a ∨ u = b ∨ u = f) f := .inr (.inr (.inr rfl))
  have hM := h.nonneg sx hl
  obtain ⟨e₁,h1,e₂,h2,e₃,h3,e₄,h4,q⟩ := exists_quad hA hγ hr c₀
  have ab {j} (hj : Small A φ g (fun u => u = x ∨ u = a ∨ u = b ∨ u = f) R M j) {l} (hl : l ∈ R) :=
    hj.quad hs hg sa sb sf q h1 h2 h3 h4 hl
  have bf {j} (hj : Small A φ g (fun u => u = x ∨ u = a ∨ u = b ∨ u = f) R M j) {l} (hl : l ∈ R) :=
    hj.quad hs hg sb sf sa q.rotate h1 h3 h4 h2 hl
  have fa {j} (hj : Small A φ g (fun u => u = x ∨ u = a ∨ u = b ∨ u = f) R M j) {l} (hl : l ∈ R) :=
    hj.quad hs hg sf sa sb q.rotate.rotate h1 h4 h2 h3 hl
  -- the comparison for one separated pair u,v
  have main (u v : Fin c) (su : (fun u => u = x ∨ u = a ∨ u = b ∨ u = f) u)
      (sv : (fun u => u = x ∨ u = a ∨ u = b ∨ u = f) v)
      (hu : Sep A γ x u) (hv : Sep A γ x v) (huv : Sep A γ u v) (hc : Covers A γ R x u v)
      (uv : ∀ {j}, Small A φ g (fun u => u = x ∨ u = a ∨ u = b ∨ u = f) R M j → ∀ {l}, l ∈ R →
        |gap φ u v j - gap φ u v l| ≤ 14*M) :
      |gap φ x u i - gap φ x u l| ≤ 26*M := by
    obtain ⟨m₁,g1,m₂,g2,m₃,g3,t⟩ := Sep.tri hA hγ hu hv huv hc
    have k1 := abs_le.mp (uv (h.of_mem g1) g3)
    have k2 := abs_le.mp ((h.of_mem g1).edge sx sv g3 t.x13 t.v13)
    have k3 := abs_le.mp ((h.of_mem g2).edge sx su g3 t.x23 t.u23)
    have T : |gap φ x u m₁ - gap φ x u m₂| ≤ 18*M := by
      unfold gap at *
      rw [abs_le]
      constructor <;> linarith [k1.1,k1.2,k2.1,k2.2,k3.1,k3.2]
    have := h.all hs hg sx su (hu.full hA hc) g1 g2 t.x12 t.u12 T hl
    linarith
  obtain ⟨p,hp,s1,s2,s3⟩ := robust_sep hs hγ hr x
  rcases hp with rfl|rfl|rfl
  · have := main a b sa sb s1 s2 s3 c₁ ab
    linarith
  · have k1 := abs_le.mp (main b f sb sf s1 s2 s3 c₂ bf)
    have k2 := abs_le.mp (ab h hl)
    unfold gap at *
    rw [abs_le]
    constructor <;> linarith [k1.1,k1.2,k2.1,k2.2]
  · have k1 := abs_le.mp (main f a sf sa s1 s2 s3 c₃ fa)
    have k2 := abs_le.mp (fa h hl)
    unfold gap at *
    rw [abs_le]
    constructor <;> linarith [k1.1,k1.2,k2.1,k2.2]

end BrualdiShen.Crossing

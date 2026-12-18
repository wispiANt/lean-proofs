module

public import Bourin.Bounds
public import Mathlib.Analysis.Convex.Cone.Extension

@[expose] public section

noncomputable section
namespace Bourin
open Finset Matrix
open scoped Matrix
variable {n : ℕ}
set_option maxHeartbeats 800000

/-- Symmetric gauges on the list of singular values. Definiteness is
unnecessary, so symmetric seminorms are included. -/
structure Gauge (N : (Fin n → ℝ) → ℝ) : Prop where
  nn : ∀ x, 0 ≤ N x
  hom : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x
  add : ∀ x y, N (x+y) ≤ N x + N y
  perm : ∀ x (σ : Equiv.Perm (Fin n)), N (x ∘ σ) = N x
  signs : ∀ x y, (∀ i, |x i| = |y i|) → N x = N y

lemma support {N : (Fin n → ℝ) → ℝ} (g : Gauge N) (x : Fin n → ℝ) (hx : x ≠ 0) :
    ∃ w : Fin n → ℝ, (∑ i, w i * x i) = N x ∧ ∀ y, (∑ i, w i * y i) ≤ N y := by
  let f : (Fin n → ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton x (N x) hx
  obtain ⟨φ,e,b⟩ := exists_extension_of_le_sublinear f N g.hom g.add (by
    rintro ⟨z,hz⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [LinearPMap.mkSpanSingleton'_apply,smul_eq_mul]
    rcases le_or_gt c 0 with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (g.nn x)).trans (g.nn _)
    · exact (g.hom c h x).ge)
  let w := fun i => φ (Pi.single i 1)
  have form (y : Fin n → ℝ) : (∑ i, w i * y i) = φ y := by
    have h : (∑ i, y i • (Pi.single i 1 : Fin n → ℝ)) = y := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv => rhs; rw [← h,map_sum]
    simp [w,mul_comm]
  refine ⟨w,?_,fun y => (form y).le.trans (b y)⟩
  rw [form,← f.domain.coe_mk x (show x ∈ f.domain from Submodule.mem_span_singleton_self _),e]
  exact LinearPMap.mkSpanSingleton'_apply_self _ _ _ _

/-- A finite layer decomposition using the least positive weight. -/
lemma layers (x y w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ t : ℝ, 0 ≤ t →
      ∑ i ∈ univ.filter (fun i => t < w i), x i ≤
      ∑ i ∈ univ.filter (fun i => t < w i), y i) :
    ∑ i, w i * x i ≤ ∑ i, w i * y i := by
  classical
  suffices ∀ m : ℕ, (univ.filter (fun i => 0 < w i)).card ≤ m →
      ∑ i, w i * x i ≤ ∑ i, w i * y i from this _ le_rfl
  intro m
  induction m generalizing w with
  | zero =>
    intro b
    have z : ∀ i, w i = 0 := by
      intro i
      by_contra e
      have := card_pos.mpr (show (univ.filter (fun i => 0 < w i)).Nonempty from
        ⟨i,mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hw i) (Ne.symm e)⟩⟩)
      omega
    simp [z]
  | succ m ih =>
    intro b
    let I := univ.filter (fun i => 0 < w i)
    by_cases hi : I.Nonempty
    · obtain ⟨i,u,v⟩ := exists_min_image I w hi
      have p := (mem_filter.mp u).2
      let z := fun j => max (w j-w i) 0
      have hz (t : ℝ) (ht : 0 ≤ t) :
          univ.filter (fun j => t < z j) = univ.filter (fun j => w i+t < w j) := by
        ext j
        simp [z,not_lt.mpr ht]
        constructor <;> intro h <;> linarith
      have r := ih z (fun _ => le_max_right ..)
        (fun t ht => by rw [hz t ht]; exact h _ (add_nonneg p.le ht)) (by
          have g : univ.filter (fun j => 0 < z j) ⊂ I := by
            rw [hz 0 le_rfl,add_zero]
            refine ⟨fun j hj => mem_filter.mpr ⟨mem_univ _,p.trans (mem_filter.mp hj).2⟩,?_⟩
            exact fun a => (lt_irrefl _) (mem_filter.mp (a u)).2
          exact Nat.le_of_lt_succ ((card_lt_card g).trans_le b))
      have f (a : Fin n → ℝ) : ∑ j, w j*a j =
          (∑ j, z j*a j) + w i * ∑ j ∈ I, a j := by
        unfold I
        rw [sum_filter,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        by_cases e : 0 < w j
        · have q := v j (mem_filter.mpr ⟨mem_univ _,e⟩)
          rw [ite_eq_left e,show z j = w j-w i from max_eq_left (sub_nonneg.mpr q)]
          ring
        · have q := le_antisymm (not_lt.mp e) (hw j)
          simp [z,q,p.le]
      rw [f x,f y]
      exact add_le_add r (mul_le_mul_of_nonneg_left (h 0 le_rfl) p.le)
    · exact ih w hw h (by change I.card ≤ _; simp [not_nonempty_iff_eq_empty.mp hi])

lemma top_ky (Y : Mat n) (I : Finset (Fin n))
    (p : ∀ i ∈ I, ∀ j ∉ I, singular Y j ≤ singular Y i) :
    ky I.card Y ≤ ∑ i ∈ I, singular Y i := by
  obtain ⟨_,_,_,h,_⟩ := paired Y Yᴴ (by simp)
  by_cases e : I = univ
  · simp [e,ky_trace]
  obtain ⟨i,hi,m⟩ := exists_max_image (univ \ I) (singular Y)
    (sdiff_nonempty.mpr (fun z => e (Subset.antisymm (subset_univ I) z)))
  apply le_trans (csSup_le ⟨_,scores_zero Y I.card⟩ (h.upper I.card _ (h.nn i)))
  rw [← sum_subset (subset_univ I) (f := fun j => max (singular Y j-singular Y i) 0)
    (fun j hj hj' => max_eq_right (sub_nonpos.mpr (m j (mem_sdiff.mpr ⟨hj,hj'⟩))))]
  rw [sum_congr rfl (g := fun j => singular Y j-singular Y i)
    (fun j hj => max_eq_left (sub_nonneg.mpr (p j hj i (mem_sdiff.mp hi).2))),
    sum_sub_distrib,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Ky Fan dominance for any symmetric gauge of the singular values. -/
theorem dominance {X Y : Mat n} (h : ∀ k, ky k X ≤ 2 * ky k Y)
    {N : (Fin n → ℝ) → ℝ} (g : Gauge N) : N (singular X) ≤ 2 * N (singular Y) := by
  classical
  by_cases e : singular X = 0
  · have z := g.hom 2 (by norm_num) 0
    rw [smul_zero] at z
    rw [e]
    linarith [g.nn (singular Y)]
  obtain ⟨w,u,v⟩ := support g _ e
  let σ := Tuple.sort w
  let τ := Tuple.sort (singular Y)
  let ρ := σ.symm.trans τ
  let y := singular Y ∘ ρ
  have mono (i j) (l : w i < w j) : y i ≤ y j := by
    have a : σ.symm i ≤ σ.symm j := by
      by_contra! m
      have b : w (σ (σ.symm j)) ≤ w (σ (σ.symm i)) := Tuple.monotone_sort w m.le
      simp at b
      exact l.not_ge b
    exact Tuple.monotone_sort (singular Y) a
  let z := fun i => max (w i) 0
  have l : ∑ i, z i * singular X i ≤ ∑ i, z i * (2*y i) := by
    apply layers _ _ z (fun i => le_max_right ..)
    intro t ht
    let I := univ.filter fun i => t < z i
    have b : ky I.card Y ≤ ∑ i ∈ I, y i := by
      have m := top_ky Y (I.map ρ.toEmbedding) (by
        intro i hi j hj
        obtain ⟨r,hr,rfl⟩ := mem_map.mp hi
        obtain ⟨s,rfl⟩ := ρ.surjective j
        have e : s ∉ I := fun a => hj (mem_map.mpr ⟨s,a,rfl⟩)
        have f : w s ≤ t := by simpa [I,z,max_le_iff,ht] using e
        have q : t < w r := by simpa [I,z,lt_max_iff,not_lt.mpr ht] using hr
        exact mono s r (f.trans_lt q))
      simpa [sum_map,y] using m
    rw [← mul_sum]
    exact (singular_lower X _ I le_rfl).trans ((h _).trans (mul_le_mul_of_nonneg_left b (by norm_num)))
  rw [← u]
  apply le_trans _ (l.trans _)
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _)
  let a := fun i => if 0 ≤ w i then y i else -y i
  have g' : N a = N (singular Y) := (g.signs a y (by intro i; unfold a; split <;> simp)).trans
    (g.perm _ ρ)
  have b := v a
  rw [g'] at b
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have nn : 0 ≤ y i := Real.sqrt_nonneg _
  rcases le_total 0 (w i) with m|m
  · simp [a,z,m]; exact le_of_eq (by ring)
  · by_cases p : 0 ≤ w i
    · simp [a,z,p]; exact le_of_eq (by ring)
    · simp [a,z,p,max_eq_right m]; nlinarith

theorem symmetric {A B Z : Mat n} (pair : MonotonePair A B) (normal : Z * Zᴴ = Zᴴ * Z)
    {N : (Fin n → ℝ) → ℝ} (g : Gauge N) :
    N (singular (A*Z*B)) ≤ 2 * N (singular (Z*(A*B))) :=
  dominance (bourin pair normal).1 g

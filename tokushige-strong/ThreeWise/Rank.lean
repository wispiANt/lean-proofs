module

public import ThreeWise.Moments

@[expose] public section

open Finset
noncomputable section
namespace ThreeWise
variable {n k j b m i : ℕ} {d v : ℝ}

private theorem bin_step (hi : i < m) (hn : m ≤ n)
    (hd : d ≤ (n:ℝ)+1-m) : bin n i*d ≤ bin n (i+1)*((i:ℝ)+1) := by
  have e : bin n (i+1)*((i:ℝ)+1) = bin n i*((n:ℝ)-i) := by
    unfold bin
    rw [← Nat.cast_sub (show i ≤ n by omega)]
    exact_mod_cast Nat.choose_succ_right_eq n i
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith [show (i:ℝ)+1 ≤ m by exact_mod_cast hi])
    (bin_pos (by omega)).le

private theorem bin_two (hi : i+2 ≤ m) (hn : m ≤ n) (hd : d ≤ (n:ℝ)+1-m)
    (hp : 0 < d) (hv : ((m:ℝ)-1)*m ≤ v*d^2) : bin n i ≤ v * bin n (i+2) := by
  have h1 := bin_step (show i < m by omega) hn hd
  have h2 := bin_step (show i+1 < m by omega) hn hd
  rw [Nat.cast_succ] at h2
  have h3 : ((i:ℝ)+1)*((i:ℝ)+1+1) ≤ v*d^2 := by
    have hi' : (i:ℝ)+2 ≤ m := by exact_mod_cast hi
    exact (mul_le_mul (by linarith : (i:ℝ)+1 ≤ m-1) (by linarith : (i:ℝ)+1+1 ≤ m)
      (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i])).trans hv
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  linarith only [mul_le_mul_of_nonneg_right h1 hp.le,
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ (i:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left h3 (bin_pos (show i+2 ≤ n by omega)).le]

theorem reflected_size (E : Family n) (hr : Reflection E k) (hk : k ≤ m)
    (hn : m ≤ n) (hd : d ≤ (n:ℝ)+1-m) (hp : 0 < d) (hv0 : 0 ≤ v)
    (hv : ((m:ℝ)-1)*m ≤ v*d^2) :
    (E.card:ℝ) ≤ (1+v)*S n k := by
  have eq := size_layers E (show n ≤ k+n by omega)
  rw [show k+n+1 = k+1+n by omega,sum_range_add] at eq
  rw [eq,Nat.cast_add,Nat.cast_sum,Nat.cast_sum,add_mul,one_mul]
  have mass' : (S n k:ℝ) = ∑ i ∈ range (k+1), bin n i := by simp [bin,S]
  rw [mass']
  refine add_le_add (sum_le_sum fun i _ => count_le E i) ?_
  let I := range (k-1)
  let f := fun i => k-(i+1)-1+2
  have hf : Set.InjOn f I := by
    intro i hi j hj
    simp only [I,mem_coe,mem_range] at hi hj
    unfold f
    omega
  have sub : I.image f ⊆ range (k+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_range] at hj ⊢
    unfold f
    omega
  have hs : (∑ i ∈ I, bin n (f i)) ≤ ∑ i ∈ range (k+1), bin n i := by
    rw [← sum_image hf]
    exact sum_le_sum_of_subset_of_nonneg sub fun i _ _ => by unfold bin; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hv0)
  rw [mul_sum]
  rw [← sum_subset (show I ⊆ range n from range_mono (by omega))
    (f := fun i => (count E (k+1+i) : ℝ)) (by
      intro i _ hi
      rw [mem_range] at hi
      rw [show k+1+i = k+(i+1) by omega,(hr (i+1) (by omega)).2 (by omega),Nat.cast_zero])]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [show k+1+i = k+(i+1) by omega]
  exact le_trans (show (count E (k+(i+1)):ℝ) ≤ bin n (k-(i+1)-1) by
    unfold bin
    exact_mod_cast (hr (i+1) (by omega)).1 (by omega))
    (bin_two (by omega) hn hd hp hv)

private theorem obstruction {K r : ℝ} (hr : 1 ≤ r) (hk : r < K)
    (cases : r = 1 ∨ 2 ≤ r) (hv : 0 ≤ v)
    (h1 : r = 1 → 16*K*v ≤ K-1) (h2 : 2 ≤ r → v ≤ 1/9) :
    K*(1+v)^2 ≤ (45/1000*K+191/1000*r)*(3*K-r+3) := by
  rcases cases with he|he
  · have ht := h1 he
    subst r
    have hv' : v ≤ 1 := by nlinarith
    have sq : (1+v)^2 ≤ 1+3*v := by nlinarith
    have pos : 0 ≤ 0.135*K^2 - 0.5245*K + 0.5695 := by
      nlinarith [sq_nonneg (K-1.943)]
    linarith only [pos,ht,mul_le_mul_of_nonneg_left sq (by linarith : 0 ≤ K)]
  · have h := h2 he
    have sq : (1+v)^2 ≤ (10/9)^2 := by nlinarith
    have mono : (45/1000*K+191/1000*2)*(3*K-2+3) ≤
        (45/1000*K+191/1000*r)*(3*K-r+3) := by
      linarith only [mul_nonneg (sub_nonneg.mpr he)
        (show 0 ≤ 528*K-191*r+191 by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left sq (show 0 ≤ K by linarith)]

theorem largest_rank (E F G : Family n) (hl : Light E) (hs : 4*k < n)
    (hj : j ≤ k) (hb : b ≤ k) (hf : Reflection F j) (hg : Reflection G b)
    (hp : S n k * S n j * S n b ≤ E.card * F.card * G.card) : 5*k ≤ n := by
  by_contra! hn
  let r := 5*(k:ℝ)-n
  have hr : 1 ≤ r := by
    unfold r
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1+n ≤ 5*k by omega)
  have hr' : r < k := by
    unfold r
    linarith [show 4*(k:ℝ) < n by exact_mod_cast hs]
  have hcase : r = 1 ∨ 2 ≤ r := by
    rcases (show 5*k = 1+n ∨ 2+n ≤ 5*k by omega) with h|h
    · left
      exact sub_eq_iff_eq_add.mpr (by exact_mod_cast h)
    · right
      exact le_sub_iff_add_le.mpr (by exact_mod_cast h)
  have kn : k ≤ n := by omega
  have kp : (0:ℝ) < k := by linarith
  obtain ⟨d,v,hd,hpos,hv,hc,h1,h2⟩ : ∃ d v : ℝ,
      d ≤ (n:ℝ)+1-k ∧ 0 < d ∧ 0 ≤ v ∧ ((k:ℝ)-1)*k ≤ v*d^2 ∧
      (r = 1 → 16*k*v ≤ k-1) ∧ (2 ≤ r → v ≤ 1/9) := by
    rcases hcase with he|he
    · refine ⟨4*k,((k:ℝ)-1)/(16*k),by unfold r at he; linarith,by positivity,
        div_nonneg (by linarith) (by positivity),?_,?_,by intro; linarith⟩
      · field_simp
        nlinarith
      · intro _
        rw [mul_div_cancel₀ _ (by positivity)]
    · refine ⟨3*k,1/9,?_,by positivity,by norm_num,by nlinarith,by intro; linarith,
        fun _ => le_rfl⟩
      linarith [show 4*(k:ℝ) < n by exact_mod_cast hs]
  have hf' := reflected_size F hf hj kn hd hpos hv hc
  have hg' := reflected_size G hg hb kn hd hpos hv hc
  have he : (S n k:ℝ) ≤ E.card*(1+v)^2 := by
    have hprod : (S n k:ℝ) * S n j * S n b ≤ (E.card:ℝ)*F.card*G.card := by exact_mod_cast hp
    have low := (hprod.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf' (by positivity)) (by positivity))).trans
        (mul_le_mul_of_nonneg_left hg' (by positivity))
    have hjp : 0 < (S n j:ℝ) := by exact_mod_cast S_positive _ _
    have hbp : 0 < (S n b:ℝ) := by exact_mod_cast S_positive _ _
    apply le_of_mul_le_mul_right _ (mul_pos hjp hbp)
    linarith only [low]
  have hh := light_deficit E hl kn
  have ha := deficit_bound kn
  have pos : 0 < (n:ℝ)-2*k+3 := by
    linarith [show 4*(k:ℝ) < n by exact_mod_cast hs]
  have bound := (mul_lt_mul_of_pos_right hh pos).trans_le
    (ha.trans (mul_le_mul_of_nonneg_left he kp.le))
  have hcard : 0 < (E.card:ℝ) := by
    have : 0 < E.card*F.card*G.card :=
      lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (S_positive _ _) (S_positive _ _)) (S_positive _ _)) hp
    exact_mod_cast (Nat.pos_of_ne_zero (fun e => by simp [e] at this) : 0 < E.card)
  have ob := obstruction hr hr' hcase hv h1 h2
  unfold r at ob
  linarith only [bound,mul_le_mul_of_nonneg_right ob hcard.le]


theorem Cross.rotate {E F G : Family n} {u : ℕ} (hc : Cross u E F G) :
    Cross u F G E := by
  intro X hx Y hy Z hz
  rw [show X ∪ Y ∪ Z = Z ∪ X ∪ Y by ac_rfl]
  exact hc Z hz X hx Y hy

theorem sparse_rank {X : Finset (Fin n)} (hn : 0 < n) (hx : Sparse k X) :
    k * X.card < n := by
  have hall : suffix n n = univ := by ext; simp
  simpa [hall] using hx n hn le_rfl

theorem light_sparse_case {E F G : Family n} {u : ℕ} (hu : u < n)
    (hE : Right E) (hF : Right F) (hG : Right G)
    (lE : Light E) (lF : Light F) (lG : Light G)
    (hc : Cross u E F G) {X Y Z : Finset (Fin n)}
    (hx : X ∈ E) (hy : Y ∈ F) (hz : Z ∈ G)
    (sx : Sparse 4 X) (sy : Sparse 4 Y) (sz : Sparse 4 Z)
    (hs : X.card + Y.card + Z.card = u)
    (hp : M n u ≤ E.card * F.card * G.card) :
    E.card*F.card*G.card = M n u ∧ Canonical u E F G ∧
    E = ball univ X.card ∧ F = ball univ Y.card ∧ G = ball univ Z.card := by
  have hxy := (balanced_max hu.le hs).1.trans hp
  have hn : 0 < n := by omega
  have rx := reflect (prefix_of_right hE hF hG (hs.symm ▸ hc :
    Cross (X.card+Y.card+Z.card) E F G)) hy hz rfl rfl sy sz
  have ry := reflect (prefix_of_right hF hG hE
    (show Cross (Y.card+Z.card+X.card) F G E by
      rw [show Y.card+Z.card+X.card = u by omega]; exact hc.rotate)) hz hx rfl rfl sz sx
  have rz := reflect (prefix_of_right hG hE hF
    (show Cross (Z.card+X.card+Y.card) G E F by
      rw [show Z.card+X.card+Y.card = u by omega]; exact hc.rotate.rotate)) hx hy rfl rfl sx sy
  have hbound : 5*X.card ≤ n ∧ 5*Y.card ≤ n ∧ 5*Z.card ≤ n := by
    rcases le_total X.card Y.card with h|h
    · rcases le_total Y.card Z.card with t|t
      · have := largest_rank G E F lG (sparse_rank hn sz) (h.trans t) t rx ry
          (by simpa [mul_assoc,mul_comm,mul_left_comm] using hxy)
        omega
      · have := largest_rank F G E lF (sparse_rank hn sy) t h rz rx
          (by simpa [mul_assoc,mul_comm,mul_left_comm] using hxy)
        omega
    · rcases le_total X.card Z.card with t|t
      · have := largest_rank G E F lG (sparse_rank hn sz) t (h.trans t) rx ry
          (by simpa [mul_assoc,mul_comm,mul_left_comm] using hxy)
        omega
      · have := largest_rank E F G lE (sparse_rank hn sx) h t ry rz hxy
        omega
  obtain ⟨e,c,_,_,v⟩ := sparse_case hu hE hF hG hc hs
    ⟨⟨X,hx,rfl,sx⟩,hbound.1⟩ ⟨⟨Y,hy,rfl,sy⟩,hbound.2.1⟩ ⟨⟨Z,hz,rfl,sz⟩,hbound.2.2⟩ hp
  exact ⟨e,c,v⟩

end ThreeWise

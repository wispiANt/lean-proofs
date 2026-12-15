module

public import Rainbow.Law

@[expose] public section
open Finset
namespace Rainbow
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (C : ℕ → Finset (X V))

/-- Above three times the order every centre set is empty. Start with one
sample per coordinate there, then process the smaller scales in reverse order. -/
def start (hc : ∀ i, Centres G i (C i)) : Stage G C 0 := by
  let n := 3*Fintype.card V
  apply Nat.decreasingInduction' (P:=Stage G C) (fun i _ _ μ => advance G C i μ (hc i))
    (Nat.zero_le n)
  refine ⟨V,univ,fun _ => 1,fun x u => row G u x,fun _ => zero_le_one,?_,?_,?_⟩
  · simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,reserve]
    exact sub_le_self _ (div_nonneg (by positivity) (by positivity))
  · intro a _
    refine ⟨fun x => neg_row G x a,?_⟩
    intro j hj c h
    have hs : K j ^ 6 ≤ 3*Fintype.card V := by
      have h1 : 1 ≤ (C j).card := card_pos.mpr ⟨c,h⟩
      exact (Nat.le_mul_of_pos_left _ h1).trans (hc j).size
    have h2 := (K_large j).trans_le (Nat.le_self_pow (by decide : 6 ≠ 0) _)
    exact ((hj.trans_lt h2).not_ge hs).elim
  · intro x y
    have eq (a : V) : 1 * sep (fun u => row G u a) x y =
        if row G x a ≠ row G y a then 1 else 0 := by
      unfold sep
      split <;> simp_all
    simp_rw [eq]
    rw [sum_boole]
    exact le_mul_of_one_le_left (by positivity) (L_bounds _).1

def part (f : X V → Bool) (x : V) := f (x,false)

lemma light (hc : ∀ i, Centres G i (C i)) {f} (hp : Protected G C 0 f)
    (i : ℕ) (x y) (hy : y ∈ near G i x) (hd : part f x = part f y) :
    (near G i x).card ≤ K i ^ 6 ∧ Balanced G i x := by
  by_contra bad
  have h : K i ^ 6 < (near G i x).card ∨ ¬ Balanced G i x :=
    or_iff_not_imp_left.mpr fun h hb => bad ⟨le_of_not_gt h,hb⟩
  obtain ⟨c,hm,ha,hb⟩ := (hc i).cover x y hy h
  have he := hp.2 i (Nat.zero_le i) c hm (x,false) (y,true) (by simpa [slack]) (by simpa [slack])
  have hn : f (y,true) = !f (y,false) := hp.1 (y,false)
  unfold part at hd
  rw [hd,hn] at he
  cases hval : f (y,false) <;> simp [hval] at he

def candidates (i : ℕ) : Finset (V × V) := (univ.filter fun x =>
  (near G i x).card ≤ K i ^ 6).biUnion fun x => (near G i x).image (fun y => (x,y))

lemma cand_size (i : ℕ) : (candidates G i).card ≤ Fintype.card V * K i ^ 6 := by
  let A := univ.filter fun x => (near G i x).card ≤ K i ^ 6
  apply card_biUnion_le.trans
  apply le_trans _ (show ∑ _x ∈ A, K i ^ 6 ≤ Fintype.card V * K i ^ 6 by
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_univ A))
  exact sum_le_sum fun x hx => card_image_le.trans (mem_filter.mp hx).2

lemma expectation (ho : Ore G 1024) (hc : ∀ i, Centres G i (C i))
    (μ : Stage G C 0) (i : ℕ) :
    ∑ a ∈ μ.S, μ.w a * ((defects G (part (μ.f a)) i).card:ℚ) ≤
      (Fintype.card V:ℚ) * (K i:ℚ)^6 * (6*(K i:ℚ)^2) := by
  let cost := fun a (z : V × V) => sep (μ.f a) (z.1,false) (z.2,true)
  have one (a) (ha : a ∈ μ.S) :
      ((defects G (part (μ.f a)) i).card:ℚ) ≤ ∑ z ∈ candidates G i, cost a z := by
    let D := defects G (part (μ.f a)) i
    have prop (z) (hz : z ∈ D) : z ∈ candidates G i ∧ cost a z = 1 := by
      obtain ⟨hm,hd,hk⟩ := mem_filter.mp hz
      obtain ⟨_,hne,hn⟩ := mem_filter.mp hm
      have hy : z.2 ∈ near G i z.1 := mem_filter.mpr ⟨mem_univ _,hne,hn,hk⟩
      have hl := (light G C hc (μ.protect a ha) i _ _ hy hd).1
      constructor
      · exact mem_biUnion.mpr ⟨z.1,mem_filter.mpr ⟨mem_univ _,hl⟩,
          mem_image.mpr ⟨z.2,hy,rfl⟩⟩
      · have hn' : μ.f a (z.2,true) = !μ.f a (z.2,false) := (μ.protect a ha).1 (z.2,false)
        unfold part at hd
        simp [cost,sep,hn',hd]
    calc
      _ = ∑ _z ∈ D, (1:ℚ) := by simp [D]
      _ = ∑ z ∈ D, cost a z := sum_congr rfl fun z hz => (prop z hz).2.symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun z hz => (prop z hz).1)
        (fun z _ _ => sep_nn _ _ _)
  calc
    _ ≤ ∑ a ∈ μ.S, μ.w a * ∑ z ∈ candidates G i, cost a z :=
      sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (one a ha) (μ.nn a)
    _ ≤ ∑ _z ∈ candidates G i, 6*(K i:ℚ)^2 := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro z hz
      obtain ⟨x,_,h⟩ := mem_biUnion.mp hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      apply (μ.lip (x,false) (y,true)).trans
      have h : (d G (x,false) (y,true):ℚ) ≤ 2*(K i:ℚ)^2 := by exact_mod_cast close G ho hy
      linarith only [h,mul_le_mul_of_nonneg_right (L_bounds 0).2
        (Nat.cast_nonneg (α:=ℚ) (d G (x,false) (y,true)))]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast cand_size G i

theorem good_cut [Nonempty V] (ho : Ore G 1024) : ∃ f, Good G f := by
  classical
  choose C hc using centres G ho
  let μ := start G C hc
  suffices ok : ∃ a ∈ μ.S, ∀ i, (defects G (part (μ.f a)) i).card ≤ K i ^ 9 by
    obtain ⟨a,ha,h⟩ := ok
    exact ⟨part (μ.f a),h,light G C hc (μ.protect a ha)⟩
  by_contra! bad
  choose! j hj using bad
  let I := μ.S.image j
  let n : ℚ := Fintype.card V
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have each (i : ℕ) : ∑ a ∈ μ.S with j a = i, μ.w a ≤ 8/K i * n := by
    have hk : 0 < (K i:ℚ) := by exact_mod_cast K_pos _
    apply le_of_mul_le_mul_right _ (pow_pos hk 9)
    rw [sum_mul]
    let D := fun a => (defects G (part (μ.f a)) i).card
    calc
      _ ≤ ∑ a ∈ μ.S, μ.w a * (D a:ℚ) := by
        rw [sum_filter]
        apply sum_le_sum
        intro a ha
        split
        · rename_i he
          apply mul_le_mul_of_nonneg_left _ (μ.nn a)
          subst i
          exact_mod_cast (hj a ha).le
        · exact mul_nonneg (μ.nn a) (by positivity)
      _ ≤ n * (K i:ℚ)^6 * (6*(K i:ℚ)^2) := expectation G C ho hc μ i
      _ ≤ _ := by
        field_simp
        norm_num
  have hm : ∑ a ∈ μ.S, μ.w a < n/2 := by
    rw [← sum_fiberwise_of_maps_to (t:=I) (g:=j) (fun a ha => mem_image_of_mem j ha) μ.w]
    apply (sum_le_sum (fun i _ => each i)).trans_lt
    rw [← sum_mul]
    linarith only [mul_lt_mul_of_pos_right (budget I) hn]
  have hres : n/2 ≤ reserve (Fintype.card V) 0 := by
    change n/2 ≤ n - 60*n/(1024:ℚ)
    linarith
  exact hm.not_ge (hres.trans μ.mass)

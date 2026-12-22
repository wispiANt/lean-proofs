module

public import KochNarayan.Maximum

@[expose] public section

namespace KN.Net
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {M : Net V} {c : Bool} {x y i j k u v w : V}

omit [Fintype V] in
lemma someA (ha : 1 ≤ M.a c) : (M.A c).Nonempty := by
  unfold a at ha; exact card_pos.mp (by omega)

omit [Fintype V] in
lemma singletonA (ha : M.a c = 1) (hi : i ∈ M.A c) : M.A c = {i} := by
  unfold a at ha
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (M.A c).card = 1 by omega)
  rw [hj] at hi
  rwa [mem_singleton.mp hi]

lemma one_size (ha : M.a c = 1) (hi : i ∈ M.A c) :
    ((M.pool i).card : ℤ) = 2 + M.r c := by
  rw [r,alpha,emptyX ha.le,singletonA ha hi,sum_singleton,card_empty,excess]; omega

lemma excess_bound (hi : i ∈ M.A c) : M.excess i ≤ M.alpha c :=
  pay hi (fun _ h => ex_nn h)

lemma toPool (hx : x ∈ M.U c) (e : M.X c = ∅) :
    ∃ i ∈ M.A c, x ∈ M.pool i := by
  have h : (M.I x).card < 2 := by
    by_contra! n
    have := mx.mpr ⟨hx,n⟩
    simp [e] at this
  have := card_pos.mpr (existsI (mu.mp hx).1)
  obtain ⟨i,eq⟩ := card_eq_one.mp (show (M.I x).card = 1 by omega)
  exact ⟨i,inside hx (by rw [eq]; simp),mp.mpr ⟨(mu.mp hx).1,eq⟩⟩

lemma noIsolated (hi : i ∈ M.A c) (hj : j ∈ M.A (!c))
    (hu : u ∈ M.pool i) (hv : v ∈ M.pool j) (n : ¬M.G u v) (t : M.miss v i ≤ 1) :
    2 ≤ M.miss u j := by
  by_contra! h
  exact opposite hi hj (mp.mp hu).1 (mp.mp hv).1 (parent hu) (parent hv)
    (singleMiss t hu (fun g => n (M.sym g))) (singleMiss (by omega) hv n)

lemma rowsTwo (hi : i ∈ M.A c) (hj : j ∈ M.A (!c))
    (e : ∀ v ∈ M.pool j, M.miss v i = 1) (hu : u ∈ M.pool i)
    (n : ¬M.full u j) : 2 ≤ M.miss u j := by
  unfold full at n; push Not at n
  obtain ⟨v,hv,f⟩ := n
  exact noIsolated hi hj hu hv f (e v hv).le

lemma moreFull (hi : i ∈ M.A c) (hj : j ∈ M.A (!c))
    (h : M.block i j < (M.pool i).card) : ∀ v ∈ M.pool j, ¬M.full v i := by
  by_contra! n
  obtain ⟨v,hv,f⟩ := n
  have b := block_ge (blocked hj (by simpa using hi : i ∈ M.A (!!c))
    (mp.mp hv).1 (parent hv) f)
  rw [block_rev] at b; omega

/-- A shared replacement or a private replacement full to both
opposite pools synchronizes their deleted rows. -/
lemma synchronize (hi : i ∈ M.A c) (hj : j ∈ M.A (!c)) (hk : k ∈ M.A (!c))
    (jk : j ≠ k) (empty : M.X (!c) = ∅) (hx : x ∈ M.U c) (xi : M.G x i)
    (fj : M.full x j) (fk : M.full x k)
    (hv : v ∈ M.pool j) (hw : w ∈ M.pool k) :
    ∃ z ∈ M.pool i, ¬M.G v z ∧ ¬M.G w z := by
  have ij : i ≠ j := by have := (ma.mp hi).2; have := (ma.mp hj).2; grind
  have ik : i ≠ k := by have := (ma.mp hi).2; have := (ma.mp hk).2; grind
  obtain ⟨z,hz,sub,n⟩ := exchange (M:=M) (R:={i,j,k}) (T:={x,v,w}) (by simp)
    (by
      intro a ha; simp at ha
      have := (ma.mp hi).1; have := (ma.mp hj).1; have := (ma.mp hk).1; grind)
    (by simp [(mu.mp hx).1,(mp.mp hv).1,(mp.mp hw).1]) (by
      have a := card_insert_le x ({v,w} : Finset V)
      have b := card_insert_le v ({w} : Finset V)
      rw [card_insert_of_notMem (by simp [ij,ik] : i ∉ ({j,k} : Finset V))]
      simp [jk] at b ⊢; omega) (by
      intro a ha; simp at ha
      rcases ha with rfl|rfl|rfl
      · exact .inl ⟨x,by simp,.inr (M.sym xi)⟩
      · exact .inl ⟨v,by simp,.inr (M.sym (parent hv))⟩
      exact .inl ⟨w,by simp,.inr (M.sym (parent hw))⟩)
  by_cases e : M.col z = c
  · obtain ⟨l,hl,hp⟩ := toPool (mu.mpr ⟨hz,by simp [e]⟩) empty
    have r := sub (home hp)
    have li : l ≠ i := by have := (ma.mp hl).2; have := (ma.mp hi).2; grind
    simp [li] at r
    have f : M.G x z := by rcases r with rfl|rfl; exact fj _ hp; exact fk _ hp
    exact (n ⟨x,by simp,.inr (M.sym f)⟩).elim
  have eq : M.I z = {i} := by
    have s : M.I z ⊆ {i} := by
      intro a ha
      have r := sub ha
      have := (ma.mp (inside (mu.mpr ⟨hz,e⟩) ha)).2
      have := (ma.mp hj).2; have := (ma.mp hk).2
      simp at r ⊢; grind
    obtain ⟨a,ha⟩ := existsI hz
    exact Subset.antisymm s (singleton_subset_iff.mpr ((mem_singleton.mp (s ha)) ▸ ha))
  exact ⟨z,mp.mpr ⟨hz,eq⟩,fun e => n ⟨v,by simp,.inr (M.sym e)⟩,
    fun e => n ⟨w,by simp,.inr (M.sym e)⟩⟩

def uniform (M : Net V) (c : Bool) (i : V) :=
  ∃ z ∈ M.pool i, ∀ j ∈ M.A (!c), ∀ v ∈ M.pool j, ∀ u ∈ M.pool i,
    M.G v u ↔ u ≠ z

lemma omitted (h : M.miss v i = 1) : ∃ z ∈ M.pool i, ¬M.G v z := by
  by_contra! f
  have := full_zero (show M.full v i from f)
  omega

lemma poolNonempty (hi : i ∈ M.A c) : (M.pool i).Nonempty :=
  card_pos.mp (by have := two (ma.mp hi).1; omega)

lemma commonMark (hi : i ∈ M.A c) (hb : 1 ≤ M.a (!c))
    (empty : M.X (!c) = ∅)
    (rows : ∀ j ∈ M.A (!c), ∀ v ∈ M.pool j, M.miss v i = 1)
    (common : ∀ j ∈ M.A (!c), ∀ k ∈ M.A (!c), j ≠ k →
      ∃ x ∈ M.U c, M.G x i ∧ M.full x j ∧ M.full x k)
    (more : 2 ≤ M.a (!c) ∨ (∀ j ∈ M.A (!c), (M.pool j).card = 2)) :
    M.uniform c i := by
  have sync : ∀ j ∈ M.A (!c), ∀ k ∈ M.A (!c), j ≠ k →
      ∀ v ∈ M.pool j, ∀ w ∈ M.pool k, ∀ z ∈ M.pool i, ¬M.G v z → ¬M.G w z := by
    intro j hj k hk ne v hv w hw z hz n
    obtain ⟨x,hx,g,fj,fk⟩ := common j hj k hk ne
    obtain ⟨t,ht,b,d⟩ := synchronize hi hj hk ne empty hx g fj fk hv hw
    by_cases e : z = t
    · exact e.symm ▸ d
    have := miss_two hz ht e n b
    have := rows j hj v hv
    omega
  obtain ⟨j,hj⟩ := someA hb
  obtain ⟨v,hv⟩ := poolNonempty hj
  obtain ⟨z,hz,n⟩ := omitted (rows j hj v hv)
  refine ⟨z,hz,?_⟩
  intro k hk w hw u hu
  have miss : ¬M.G w z := by
    by_cases ne : j = k
    · subst k
      rcases more with many|sz
      · have hn : ∃ k ∈ M.A (!c), k ≠ j := by
          by_contra! e
          have h : (M.A (!c)).card ≤ 1 := card_le_one_iff.mpr
            (fun {a b} ha hb => (e a ha).trans (e b hb).symm)
          unfold a at many; omega
        obtain ⟨k,hk,ne⟩ := hn
        obtain ⟨t,ht⟩ := poolNonempty hk
        exact sync k hk j hj ne t ht w hw z hz (sync j hj k hk ne.symm v hv t ht z hz n)
      have p := noIsolated hi hj hz hv (fun e => n (M.sym e)) (rows j hj v hv).le
      intro g
      have t := pay (f:=fun t => 1 - bit (¬M.G z t)) hw
        (fun t _ => sub_nonneg.mpr (bit_le _))
      (try dsimp only at t)
      rw [no (not_not.mpr (M.sym g)),sum_sub_distrib,mass,sz j hj] at t
      unfold Net.miss at p; omega
    exact sync j hj k hk ne v hv w hw z hz n
  exact ⟨fun e eq => miss (eq ▸ e),singleMiss (rows k hk w hw).le hz miss u hu⟩

lemma commonCount (hi : i ∈ M.A c) (hj : j ∈ M.A (!c)) (hk : k ∈ M.A (!c))
    (ej : ∀ v ∈ M.pool j, M.miss v i = 1) (ek : ∀ v ∈ M.pool k, M.miss v i = 1)
    (bj : M.block i j = (M.pool j).card) (bk : M.block i k = (M.pool k).card) :
    2*((M.pool i).card : ℤ) - (M.pool j).card - (M.pool k).card ≤
      2*(((M.pool i).filter fun u => M.full u j ∧ M.full u k).card : ℤ) := by
  let S := (M.pool i).filter fun u => M.full u j ∧ M.full u k
  have h := lower (s:=M.pool i \ S) (n:=2) (f:=fun u => M.miss u j + M.miss u k) (by
    intro u hu
    obtain ⟨a,b⟩ := mem_sdiff.mp hu
    (try dsimp only)
    by_cases n : M.full u j
    · have := rowsTwo hi hk ek a (fun f => b (mem_filter.mpr ⟨a,n,f⟩))
      linarith [M.miss_nn u j]
    linarith [rowsTwo hi hj ej a n,M.miss_nn u k])
  have e := h.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
    (fun u _ _ => add_nonneg (M.miss_nn u j) (M.miss_nn u k)))
  rw [sum_add_distrib] at e
  rw [block_rev] at bj bk
  unfold block at bj bk
  have d := card_sdiff_add_card_eq_card (show S ⊆ M.pool i from filter_subset ..)
  change _ ≤ 2*(S.card : ℤ)
  omega

lemma noSharedOpp (hi : i ∈ M.A c) (_hj : j ∈ M.A (!c)) (_hk : k ∈ M.A (!c))
    (ne : j ≠ k) (hy : y ∈ M.X (!c)) (jy : j ∈ M.I y) (ky : k ∈ M.I y)
    (zero : ∀ w ∈ M.X (!c), M.k (!c) w = 0) :
    ((M.pool i).filter (fun u => M.full u j ∧ M.full u k)).card ≤ (M.X (!c)).card := by
  let S := (M.pool i).filter (fun u => M.full u j ∧ M.full u k)
  let f := fun u w => bit (M.I w = {j,k} ∧ ¬M.G u w)
  have l := lower (s:=S) (n:=2) (f:=fun u => ∑ w ∈ M.X (!c), f u w) (by
    intro u hu
    obtain ⟨hp,fj,fk⟩ := mem_filter.mp hu
    obtain ⟨v,hv,ev,_,nv⟩ := same hy jy ky ne (mp.mp hp).1 fj fk
    obtain ⟨w,hw,ew,n,nw⟩ := same hv (i:=j) (j:=k) (by rw [ev]; simp)
      (by rw [ev]; simp) ne (mp.mp hp).1 fj fk
    have h := pay2 (f:=f u) hw hv n (fun _ _ => bit_nn _)
    rw [show f u w = 1 from yes ⟨ew,nw⟩,show f u v = 1 from yes ⟨ev,nv⟩] at h
    exact h)
  (try dsimp only at l)
  rw [sum_comm] at l
  have r : (∑ w ∈ M.X (!c), ∑ u ∈ S, f u w) ≤ ∑ _ ∈ M.X (!c), (2:ℤ) := by
    apply sum_le_sum
    intro w hw
    by_cases e : M.I w = {j,k}
    · have t : M.miss w i ≤ M.z (!c) w := by
        rw [z,Bool.not_not]
        exact pay hi (fun _ _ => M.miss_nn _ _)
      have d : M.d w = 2 := by simp [Net.d,e,ne]
      have z := zero w hw
      unfold Net.k at z
      have h : M.miss w i ≤ 2 := by have := M.z_le (!c) w; omega
      refine le_trans ?_ h
      have fe : ∀ u, f u w = bit (¬M.G w u) := fun u => by simp [f,e,M.rev u w]
      simp_rw [fe]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => bit_nn _)
    simp [f,bit,e]
  rw [mass] at r
  change S.card ≤ _
  omega

/-- If a center edge survives, every missed pair must touch a row or column
with at least two misses. Each such line has size at most twice its
excess over one. The block therefore has at most four misses. -/
lemma equalEdge (hi : i ∈ M.A c) (hj : j ∈ M.A (!c))
    (e : M.G i j) (p : (M.pool j).card ≤ (M.pool i).card)
    (b : M.block i j = (M.pool j).card + (1:ℤ)) :
    (M.pool i).card = (M.pool j).card ∧ (M.pool j).card ≤ 3 := by
  have a := poolFull hi hj e
  have d := poolFull hj (by simpa using hi : i ∈ M.A (!!c)) (M.sym e)
  have l := block_ge d
  rw [block_rev] at l
  have eq : (M.pool i).card = (M.pool j).card := by
    by_contra n
    have t : ∀ u ∈ M.pool i, M.miss u j = 1 :=
      fun _ hu => tight d (by rw [block_rev]; omega) hu
    have h := lower (s:=M.pool j) (f:=fun v => M.miss v i) (n:=2)
      (fun v hv => rowsTwo hj (by simpa using hi : i ∈ M.A (!!c)) t hv (a v hv))
    change _ ≤ M.block i j at h
    have := two (ma.mp hj).1
    omega
  have bound : M.block i j ≤
      2*(M.block i j - (M.pool j).card) + 2*(M.block j i - (M.pool i).card) := by
    let f := fun u v => if 2 ≤ M.miss v i then bit (¬M.G u v) else 0
    let g := fun u v => if 2 ≤ M.miss u j then bit (¬M.G u v) else 0
    have he : M.block i j ≤ ∑ v ∈ M.pool j, ∑ u ∈ M.pool i, (f u v + g u v) := by
      apply sum_le_sum
      intro v hv
      apply sum_le_sum
      intro u hu
      rw [M.rev v u]
      by_cases m : M.G u v
      · simp [m,f,g,bit]
      by_cases t : 2 ≤ M.miss v i
      · unfold f g; rw [if_pos t]; split <;> simp [m,bit]
      have q := noIsolated hi hj hu hv m (by omega)
      simp [f,g,t,q]
    simp_rw [sum_add_distrib] at he
    rw [sum_comm (s:=M.pool j) (t:=M.pool i) (f:=fun v u => g u v)] at he
    apply he.trans
    apply add_le_add
    · rw [block,← mul_one ((M.pool j).card : ℤ),← mass,← sum_sub_distrib,mul_sum]
      apply sum_le_sum
      intro v hv
      have h := nonfull (a v hv)
      have ff : ∀ u, f u v = if 2 ≤ M.miss v i then bit (¬M.G v u) else 0 :=
        fun u => by unfold f; rw [M.rev u v]
      simp_rw [ff]
      by_cases t : 2 ≤ M.miss v i
      · simp only [if_pos t]; unfold miss at *; omega
      simp only [if_neg t,sum_const_zero]; omega
    rw [block,← mul_one ((M.pool i).card : ℤ),← mass,← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro u hu
    have h := nonfull (d u hu)
    by_cases t : 2 ≤ M.miss u j
    · simp only [g,if_pos t]; unfold miss at *; omega
    simp only [g,if_neg t,sum_const_zero]; omega
  rw [block_rev M j i] at bound
  exact ⟨eq,by omega⟩

end
end KN.Net

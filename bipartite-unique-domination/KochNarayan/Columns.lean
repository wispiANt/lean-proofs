module

public import KochNarayan.Charges

@[expose] public section

namespace KN
open Finset
open scoped Classical
noncomputable section

lemma simultaneous {V : Type} {s : Finset V} {f g : V → V}
    (hf : ∃ u ∈ s, ∃ v ∈ s, f u ≠ f v) (hg : ∃ u ∈ s, ∃ v ∈ s, g u ≠ g v) :
    ∃ u ∈ s, ∃ v ∈ s, f u ≠ f v ∧ g u ≠ g v := by
  obtain ⟨x,hx,y,hy,ne⟩ := hf
  obtain ⟨a,ha,b,hb,ng⟩ := hg
  by_contra! h
  have eq : ∀ u ∈ s, g u = g x := by
    intro u hu
    by_cases e : f u = f x
    · exact (h u hu y hy (e ▸ ne)).trans (h x hx y hy ne).symm
    exact h u hu x hx e
  exact ng ((eq a ha).trans (eq b hb).symm)

namespace Net
variable {V : Type} [Fintype V] (M : Net V)

def dense (i j : V) := M.G i j ∧ M.block i j ≤ (M.pool j).card
def wired (w j : V) := ∀ i ∈ M.I w, M.G i j
def fee (c : Bool) (w v : V) := bit (M.d w = 2 ∧ 2 ≤ M.z c w ∧ ¬M.G w v)
def pot (c : Bool) (j : V) (b : Bool) :=
  ∑ w ∈ (M.X c).filter (fun w => decide (M.wired w j) = b), ∑ v ∈ M.pool j, M.fee c w v
def unit (v i : V) := bit (¬M.full v i)
/-- Twice the contribution of column j to the budget in (4). -/
def rescue (c : Bool) (x j : V) :=
  2 * (∑ i ∈ M.I x, M.loss i j) + M.pot c j false + M.pot c j true

variable {M} {c : Bool} {x y i j v w h : V}

lemma poolFull (hi : i ∈ M.A c) (hj : j ∈ M.A (!c)) (e : M.G i j) :
    ∀ v ∈ M.pool j, ¬M.full v i :=
  fun _ hv => edgeMiss (ma.mp hi).1 (ma.mp hj).1 e (mp.mp hv).1

lemma mapMiss [Nonempty V] (hi : i ∈ M.A c) (hj : j ∈ M.A (!c)) (e : M.dense i j) :
    ∃ f : V → V, (∃ u ∈ M.pool j, ∃ v ∈ M.pool j, f u ≠ f v) ∧
      ∀ v ∈ M.pool j, ∀ w ∈ M.pool i, ¬M.G v w → f v = w := by
  have b := poolFull hi hj e.1
  have pick : ∀ v, ∃ w, v ∈ M.pool j → w ∈ M.pool i ∧ ¬M.G v w := by
    intro v
    by_cases hv : v ∈ M.pool j
    · have n := b v hv
      unfold full at n
      push Not at n
      obtain ⟨w,hw,ne⟩ := n
      exact ⟨w,fun _ => ⟨hw,ne⟩⟩
    exact ⟨v,by simp [hv]⟩
  choose f hf using pick
  have spec : ∀ v ∈ M.pool j, ∀ w ∈ M.pool i, ¬M.G v w → f v = w := by
    intro v hv w hw n
    by_contra ne
    have := tight b e.2 hv
    have := miss_two (hf v hv).1 hw ne (hf v hv).2 n
    omega
  have surj : ∀ w ∈ M.pool i, ∃ v ∈ M.pool j, f v = w := by
    intro w hw
    have n := edgeMiss (ma.mp hj).1 (ma.mp hi).1 (M.sym e.1) (mp.mp hw).1
    unfold full at n
    push Not at n
    obtain ⟨v,hv,n⟩ := n
    exact ⟨v,hv,spec v hv w hw (fun g => n (M.sym g))⟩
  obtain ⟨a,ha,b,hb,n⟩ := one_lt_card.mp (two (ma.mp hi).1)
  obtain ⟨u,hu,fu⟩ := surj a ha
  obtain ⟨v,hv,fv⟩ := surj b hb
  exact ⟨f,⟨u,hu,v,hv,by rw [fu,fv]; exact n⟩,spec⟩

lemma denseWitness (hi : i ∈ M.A c) (hh : h ∈ M.A c) (hj : j ∈ M.A (!c))
    (ne : i ≠ h) (ei : M.dense i j) (eh : M.dense h j) :
    ∃ w ∈ M.X c, M.I w = {i,h} ∧ M.wired w j ∧
      2 ≤ ∑ v ∈ M.pool j, M.fee c w v := by
  letI : Nonempty V := ⟨i⟩
  obtain ⟨f,hf,sf⟩ := mapMiss hi hj ei
  obtain ⟨g,hg,sg⟩ := mapMiss hh hj eh
  obtain ⟨u,hu,v,hv,nf,ng⟩ := simultaneous hf hg
  have cover : ∀ k (p : V → V), p u ≠ p v →
      (∀ z ∈ M.pool j, ∀ w ∈ M.pool k, ¬M.G z w → p z = w) →
      ∀ w ∈ M.pool k, M.covers {u,v} w := by
    intro k p n spec w hw
    by_cases e : M.G u w
    · exact ⟨u,by simp,.inr (M.sym e)⟩
    have e' : M.G v w := by
      by_contra m
      exact n ((spec _ hu _ hw e).trans (spec _ hv _ hw m).symm)
    exact ⟨v,by simp,.inr (M.sym e')⟩
  have ji : j ≠ i := by have := M.bip ei.1; grind
  have jh : j ≠ h := by have := M.bip eh.1; grind
  obtain ⟨w,hw,eq,_,_,mu',mv'⟩ := pair (ma.mp hi).1 (ma.mp hh).1 ne
    (mp.mp hu).1 (mp.mp hv).1 (by
      intro k hk
      refine .inr ⟨j,mem_sdiff.mpr ⟨(ma.mp hj).1,by simp [ji,jh]⟩,?_⟩
      simp at hk; rcases hk with rfl|rfl
      · exact ei.1
      exact eh.1) (cover i f nf sf) (cover h g ng sg)
  have col := M.bip (mi.mp (show i ∈ M.I w by rw [eq]; simp)).2
  rw [(ma.mp hi).2] at col
  have dw : M.d w = 2 := by simp [d,eq,ne]
  have un : ¬M.G w u := fun e => mu' (M.sym e)
  have vn : ¬M.G w v := fun e => mv' (M.sym e)
  have uv : u ≠ v := fun e => nf (congrArg f e)
  have z : 2 ≤ M.z c w := (miss_two hu hv uv un vn).trans
    (pay hj (fun _ _ => M.miss_nn w _))
  refine ⟨w,mx.mpr ⟨mu.mpr ⟨hw,col⟩,by simp [eq,ne]⟩,eq,?_,?_⟩
  · simp [wired,eq,ei.1,eh.1]
  have p := pay2 (f:=M.fee c w) hu hv uv (fun _ _ => bit_nn _)
  simpa only [fee,yes (show M.d w = 2 ∧ 2 ≤ M.z c w ∧ ¬M.G w u from ⟨dw,z,un⟩),
    yes (show M.d w = 2 ∧ 2 ≤ M.z c w ∧ ¬M.G w v from ⟨dw,z,vn⟩),one_add_one_eq_two] using p

/-- Pair tight center-edge blocks with a reference tight block. Two
simultaneous changes of missed row give a shared witness with two
eligible misses. Both of its center neighbors are incident with j. -/
lemma densePot (hx : x ∈ M.X c) (hj : j ∈ M.A (!c)) :
    2*((M.I x).filter (fun i => M.dense i j)).card - (2 : ℤ) ≤ M.pot c j true := by
  let S := (M.I x).filter fun i => M.dense i j
  let T := (M.X c).filter fun w => decide (M.wired w j) = true
  let f := fun w => ∑ v ∈ M.pool j, M.fee c w v
  have nn : ∀ w ∈ T, 0 ≤ f w := fun _ _ => sum_nonneg fun _ _ => bit_nn _
  by_cases hs : S.Nonempty
  · obtain ⟨i,hi⟩ := hs
    obtain ⟨hix,ei⟩ := mem_filter.mp hi
    have b := gather (S.erase i) T (fun k w => M.I w = {i,k}) f nn 2 (by decide) (by
      intro k hk l hl w _ a b
      exact pair_unique (mem_erase.mp hk).1 (mem_erase.mp hl).1 (a.symm.trans b)) (by
      intro k hk
      obtain ⟨ne,hk⟩ := mem_erase.mp hk
      obtain ⟨hkx,ek⟩ := mem_filter.mp hk
      obtain ⟨w,hw,eq,wire,fees⟩ := denseWitness (inside (mx.mp hx).1 hix)
        (inside (mx.mp hx).1 hkx) hj ne.symm ei ek
      exact fees.trans (pay (mem_filter.mpr ⟨mem_filter.mpr ⟨hw,by simp [wire]⟩,eq⟩)
        (fun w hw => nn w (mem_filter.mp hw).1)))
    change 2*(S.card : ℤ)-2 ≤ ∑ w ∈ T, f w
    have := card_erase_add_one hi
    omega
  change 2*(S.card : ℤ)-2 ≤ ∑ w ∈ T, f w
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
  have := sum_nonneg nn
  omega

lemma eligible (hx : x ∈ M.X c) (hi : i ∈ M.I x) (hj : j ∈ M.A (!c))
    (hv : v ∈ M.pool j) (f : M.full v i) (n : ¬M.G x v) :
    2 ≤ M.miss x j := by
  by_contra! h
  exact opposite (inside (mx.mp hx).1 hi) hj (mu.mp (mx.mp hx).1).1 (mp.mp hv).1
    (mi.mp hi).2 (parent hv) (fun z hz _ => f z hz) (singleMiss (by omega) hv n)

/-- Count misses at one vertex v of the opposite pool. Two distinct
witnesses for each pair with the reference pool pay for one full pool.
They cannot be wired because v is full to a reference pool. -/
lemma loosePot (hx : x ∈ M.X c) (hj : j ∈ M.A (!c)) (hv : v ∈ M.pool j) :
    let T := (M.X c).filter fun w => decide (M.wired w j) = false
    2*M.d x - 2 + 2*bit (¬M.hits v x) ≤
      2*(∑ i ∈ M.I x, M.unit v i) + ∑ w ∈ T, M.fee c w v := by
  intro T
  let S := (M.I x).filter (M.full v)
  have spec : (∑ i ∈ M.I x, M.unit v i) = M.d x - S.card := by
    have h : (∑ i ∈ M.I x, M.unit v i) + (S.card : ℤ) = M.d x := by
      have e : (S.card : ℤ) = ∑ i ∈ M.I x, bit (M.full v i) := by
        simp only [bit, ← sum_filter, mass, mul_one]; rfl
      rw [e, ← sum_add_distrib]
      have h : ∀ i, M.unit v i + bit (M.full v i) = 1 := by
        intro i; by_cases h : M.full v i <;> simp [unit,bit,h]
      simp [h,d]
    omega
  rw [spec]
  have nn : ∀ w ∈ T, 0 ≤ M.fee c w v := fun _ _ => bit_nn _
  by_cases hs : S.Nonempty
  · obtain ⟨i,hi⟩ := hs
    obtain ⟨hix,fi⟩ := mem_filter.mp hi
    rw [no (not_not.mpr (show M.hits v x from ⟨i,hix,fi⟩))]
    have b := gather (S.erase i) T (fun k w => M.I w = {i,k}) (fun w => M.fee c w v)
      nn 2 (by decide) (by
        intro k hk l hl w _ a b
        exact pair_unique (mem_erase.mp hk).1 (mem_erase.mp hl).1 (a.symm.trans b)) (by
        intro k hk
        obtain ⟨ne,hk⟩ := mem_erase.mp hk
        obtain ⟨hkx,fk⟩ := mem_filter.mp hk
        obtain ⟨u,hu,eu,_,nu⟩ := same hx hix hkx ne.symm (mp.mp hv).1 fi fk
        obtain ⟨w,hw,ew,wu,nw⟩ := same hu (i:=i) (j:=k) (by rw [eu]; simp)
          (by rw [eu]; simp) ne.symm (mp.mp hv).1 fi fk
        have aux : ∀ z ∈ M.X c, M.I z = {i,k} → ¬M.G v z →
            z ∈ T.filter (fun w => M.I w = {i,k}) ∧ M.fee c z v = 1 := by
          intro z hz eq n
          have iz : i ∈ M.I z := by rw [eq]; simp
          have nw : ¬M.wired z j := fun e =>
            poolFull (inside (mx.mp hx).1 hix) hj (e i iz) v hv fi
          have m : ¬M.G z v := fun e => n (M.sym e)
          have z2 : 2 ≤ M.z c z := (eligible hz iz hj hv fi m).trans
            (pay hj (fun _ _ => M.miss_nn z _))
          exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hz,by simp [nw]⟩,eq⟩,
            yes ⟨by simp [d,eq,ne.symm],z2,m⟩⟩
        obtain ⟨tu,fu⟩ := aux u hu eu nu
        obtain ⟨tw,fw⟩ := aux w hw ew nw
        have p := pay2 (f:=fun w => M.fee c w v) tw tu wu
          (fun w hw => nn w (mem_filter.mp hw).1)
        (try dsimp only at p)
        rw [fw,fu] at p
        exact p)
    have := card_erase_add_one hi
    (try dsimp only at b)
    omega
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
  have := bit_le (¬M.hits v x)
  have := sum_nonneg nn
  omega

lemma potNN (M : Net V) (c : Bool) (j : V) (b : Bool) : 0 ≤ M.pot c j b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => bit_nn _

lemma rescueNN (hx : x ∈ M.X c) (hj : j ∈ M.A (!c)) : 0 ≤ M.rescue c x j := by
  unfold rescue
  have h : 0 ≤ ∑ i ∈ M.I x, M.loss i j :=
    sum_nonneg fun _ hi => loss_nn (inside (mx.mp hx).1 hi) hj
  linarith [M.potNN c j false,M.potNN c j true]

lemma zeroMiss (hx : x ∈ M.X c) (hj : j ∈ M.A (!c)) (e : M.miss x j = 0) :
    2*M.d x*M.excess j ≤ M.rescue c x j := by
  have f : M.full x j := by by_contra n; have := nonfull n; omega
  have h := lower (s:=M.I x) (f:=fun i => M.loss i j) (n:=M.excess j) (by
    intro i hi
    have ai := inside (mx.mp hx).1 hi
    have out := (mu.mp (mx.mp hx).1).1
    have n : ¬M.G i j := fun g => edgeMiss (ma.mp hj).1 (ma.mp ai).1 (M.sym g) out f
    have := block_ge (blocked ai hj out (mi.mp hi).2 f)
    (try dsimp only); unfold loss excess; rw [no n]; omega)
  unfold rescue d
  linarith [M.potNN c j false,M.potNN c j true]

lemma residual (_hi : i ∈ M.A c) (_hj : j ∈ M.A (!c)) :
    (∑ v ∈ M.pool j, M.unit v i) - 2 - bit (M.dense i j) ≤ M.loss i j := by
  have h : (∑ v ∈ M.pool j, M.unit v i) ≤ M.block i j := by
    apply sum_le_sum
    intro v _
    unfold unit
    by_cases n : M.full v i
    · rw [no (not_not.mpr n)]; exact M.miss_nn _ _
    rw [yes n]; exact nonfull n
  unfold loss
  by_cases e : M.G i j
  · rw [yes e]
    by_cases p : M.dense i j
    · rw [yes p]; omega
    have b : (M.pool j).card < M.block i j := lt_of_not_ge (fun le => p ⟨e,le⟩)
    have u := sum_le_sum (s:=M.pool j) (f:=fun v => M.unit v i) (g:=fun _ => (1:ℤ))
      (fun _ _ => bit_le _)
    (try dsimp only at u)
    rw [mass,mul_one] at u
    rw [no p]; omega
  rw [no e]; have := bit_nn (M.dense i j); omega

/-- The doubled column estimate (5). A single miss of x is worth an extra
unit since the missed vertex cannot be full to any pool in I x. -/
lemma column (hx : x ∈ M.X c) (hj : j ∈ M.A (!c)) :
    2*((M.d x-1)*M.excess j - 3 + bit (M.miss x j = 1)) ≤ M.rescue c x j := by
  have b := sum_le_sum (s:=M.pool j) (fun v hv => loosePot hx hj hv)
  rw [sum_add_distrib,sum_add_distrib,mass,← mul_sum,← mul_sum,
    sum_comm (s:=M.pool j) (t:=M.I x),sum_comm (s:=M.pool j)
      (t:=(M.X c).filter fun w => decide (M.wired w j) = false)] at b
  have h := sum_le_sum (s:=M.I x) (fun i hi => residual (inside (mx.mp hx).1 hi) hj)
  rw [sum_sub_distrib,sum_sub_distrib,mass] at h
  have e : (∑ i ∈ M.I x, bit (M.dense i j)) =
      (((M.I x).filter fun i => M.dense i j).card : ℤ) := by
    simp only [bit,← sum_filter,mass,mul_one]
  rw [e] at h
  have special : bit (M.miss x j = 1) ≤ ∑ v ∈ M.pool j, bit (¬M.hits v x) := by
    by_cases eq : M.miss x j = 1
    · have n : ¬M.full x j := fun f => by have := full_zero f; omega
      unfold full at n
      push Not at n
      obtain ⟨v,hv,n⟩ := n
      have hn : ¬M.hits v x := by
        rintro ⟨i,hi,f⟩
        have := eligible hx hi hj hv f n
        omega
      rw [yes eq,← yes hn]
      exact pay hv (fun _ _ => bit_nn _)
    rw [no eq]; exact sum_nonneg fun _ _ => bit_nn _
  have dp := densePot hx hj
  unfold rescue excess d pot
  unfold d at b
  unfold pot at dp
  linarith

lemma twoColumn (hx : x ∈ M.X c) (hj : j ∈ M.A (!c)) (ha : M.a c = 2)
    (e : M.miss x j = 1) :
    2*(M.excess j-1) ≤ M.rescue c x j := by
  have dx : M.d x = 2 := by have := d2 hx; have := da hx; omega
  by_cases h : ∃ i ∈ M.I x, M.G i j
  · obtain ⟨i,hi,g⟩ := h
    have b := block_ge (poolFull (inside (mx.mp hx).1 hi) hj g)
    have p := pay (f:=fun i => M.loss i j) hi
      (fun _ ht => loss_nn (inside (mx.mp hx).1 ht) hj)
    have h : M.excess j - 1 ≤ M.loss i j := by unfold loss excess; rw [yes g]; omega
    unfold rescue
    linarith [M.potNN c j false,M.potNN c j true]
  have den : ((M.I x).filter (fun i => M.dense i j)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact h ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
  have b := sum_le_sum (s:=M.pool j) (fun v hv => loosePot hx hj hv)
  rw [sum_add_distrib,sum_add_distrib,mass,← mul_sum,← mul_sum,
    sum_comm (s:=M.pool j) (t:=M.I x),sum_comm (s:=M.pool j)
      (t:=(M.X c).filter fun w => decide (M.wired w j) = false),dx] at b
  have u := sum_le_sum (s:=M.I x) (fun i hi => residual (inside (mx.mp hx).1 hi) hj)
  rw [sum_sub_distrib,sum_sub_distrib,mass] at u
  have e' : (∑ i ∈ M.I x, bit (M.dense i j)) = 0 := by
    simp only [bit,← sum_filter,den,sum_empty]
  rw [e'] at u
  have n : ¬M.full x j := fun f => by have := full_zero f; omega
  unfold full at n
  push Not at n
  obtain ⟨v,hv,n⟩ := n
  have hn : ¬M.hits v x := by
    rintro ⟨i,hi,f⟩
    have := eligible hx hi hj hv f n
    omega
  have p := pay (f:=fun v => bit (¬M.hits v x)) hv (fun _ _ => bit_nn _)
  (try dsimp only at p)
  rw [yes hn] at p
  unfold d at dx
  unfold rescue excess pot
  have pp := M.potNN c j true
  unfold pot at pp
  linarith

end Net
end
end KN

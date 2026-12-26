module
public import JBalanceCount
public import JReverse
public import PFlow
@[expose] public section
namespace Joint
open KS KSRandom Finset KSDouble KSAttachment Pin
open Par (isoV iso_out iso_iff add_free add_diff gain_two order_bound)
noncomputable section
open scoped Classical
variable {n : ℕ} {s : Board n} {p : ℝ} {x y z w : Fin n}

theorem triple_iso (h : x ∈ isoV (U.net s)) (a : Hi s y) (b : Hi s z)
    (c : Hi s w) (d : y < z) (e : z < w) :
    isoV (U.net (triple s x y z w)) = (isoV (U.net s)).erase x := by
  have g := original_ext h a b c d e
  have row := triple_net_row h a b c d e
  ext i
  rw [mem_erase,iso_iff,iso_iff]
  constructor
  · intro hi
    exact ⟨fun eq => hi y (eq.symm ▸ (row y).mpr (.inl rfl)),fun j m => hi j (g.old i j m)⟩
  rintro ⟨ne,hi⟩ j m
  have eq := (g.new i j m (hi j)).resolve_left ne
  subst j
  have out := iso_out (iso_iff.mpr hi)
  rcases (row i).mp (U.sym _ _ _ m) with rfl|rfl|rfl
  · exact out a.1
  · exact out b.1
  exact out c.1

theorem triple_high (h : x ∈ isoV (U.net s)) (a : Hi s y) (b : Hi s z)
    (c : Hi s w) (d : y < z) (e : z < w) :
    highV (U.net (triple s x y z w)) = insert x (highV (U.net s)) := by
  have g := triple_ext h a b c d e
  ext i
  rw [mem_high,mem_insert,mem_high,Hi,Hi,triple_W h a.1 b.1 d c.1,mem_insert]
  constructor
  · rintro ⟨u,v⟩
    by_cases ne : i = x
    · exact .inl ne
    refine .inr ⟨u.resolve_left ne,?_⟩
    by_cases m : H (triple s x y z w) x i
    · exact g.ends i m
    apply le_trans v
    apply card_le_card
    intro j q
    have ed := (mem_filter.mp q).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra no
    have eq := (g.new i j ed no).resolve_left ne
    subst j
    exact m (core_sym (U.sym _) _ _ ed)
  rintro (rfl|⟨u,v⟩)
  · exact ⟨.inl rfl,g.high⟩
  exact ⟨.inr u,v.trans (card_le_card fun j q =>
    mem_filter.mpr ⟨mem_univ _,g.old i j (mem_filter.mp q).2⟩)⟩

theorem mem_fwd :
    (x,y,z,w) ∈ forward s ↔ x ∈ isoV (U.net s) ∧ Hi s y ∧ Hi s z ∧ Hi s w ∧ y < z ∧ z < w := by
  simp only [forward,choice_mem,mem_high]

private theorem gain_one {e : Fin n × Fin n} (h : e ∉ s) :
    weight p (insert e s) * (1-p) = weight p s * p := by
  have eq : univ \ s = insert e (univ \ insert e s) := by
    ext i; by_cases a : i = e <;> simp [a,h]
  unfold weight
  rw [prod_insert h,eq,prod_insert (by simp)]
  ring

theorem gain_three (h : x ∈ isoV (U.net s)) (a : Hi s y) (b : Hi s z)
    (c : Hi s w) (d : y < z) (e : z < w) :
    weight p (triple s x y z w) * (1-p)^3 = weight p s * p^3 := by
  have no : U.key x w ∉ Par.add s x y z := by
    simp [Par.add,(add_diff (x:=x) (d.trans e)).symm,(add_diff (x:=x) e).symm,add_free h c.1]
  rw [triple,pow_succ,← mul_assoc,mul_right_comm,gain_one no,mul_right_comm,
    gain_two h a.1 b.1 d]
  ring

theorem balance (p : ℝ) (f : Board n → ℝ) :
    avg p (fun s => (1-p)^3 * (rev3 s).card * f s) =
    avg p (fun s => p^3 * ∑ m ∈ forward s, f (move s m)) := by
  symm
  unfold avg
  have eqw (s : Board n) : weight p s * ((1-p)^3 * (rev3 s).card * f s) =
      ∑ _ ∈ rev3 s, weight p s * (1-p)^3 * f s := by rw [sum_const,nsmul_eq_mul]; ring
  simp only [eqw,mul_sum]
  rw [sum_sigma',sum_sigma']
  refine sum_bij (fun a _ => ⟨move a.1 a.2,a.2.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨s,x,y,z,w⟩ ha
    obtain ⟨h,a,b,c,d,e⟩ := mem_fwd.mp (mem_sigma.mp ha).2
    exact mem_sigma.mpr ⟨mem_univ _,triple_rev h a b c d e⟩
  · rintro ⟨s,x,y,z,w⟩ ha ⟨t,k,u,v,l⟩ hb eq
    obtain ⟨h,a,b,c,d,e⟩ := mem_fwd.mp (mem_sigma.mp ha).2
    obtain ⟨h',a',b',c',d',e'⟩ := mem_fwd.mp (mem_sigma.mp hb).2
    have xt : x = k := congrArg (fun b => b.2) eq
    subst k
    obtain ⟨rfl,rfl,rfl,rfl⟩ := triple_inj h a b c d e h' a' b' c' d' e' (congrArg Sigma.fst eq)
    rfl
  · rintro ⟨t,x⟩ ht
    obtain ⟨s,y,z,w,h,a,b,c,d,e,rfl⟩ := triple_exists (show x ∈ rev3 t from (mem_sigma.mp ht).2)
    exact ⟨⟨s,x,y,z,w⟩,mem_sigma.mpr ⟨mem_univ _,mem_fwd.mpr ⟨h,a,b,c,d,e⟩⟩,rfl⟩
  · rintro ⟨s,x,y,z,w⟩ ha
    obtain ⟨h,a,b,c,d,e⟩ := mem_fwd.mp (mem_sigma.mp ha).2
    change weight p s * (p^3 * f (triple s x y z w)) = weight p (triple s x y z w) * (1-p)^3 * _
    rw [gain_three h a b c d e,mul_assoc]
    rfl

def flow (n : ℕ) (p : ℝ) : Par.Flow n (Mark n) p 3 :=
  ⟨forward,move,fun s => (1-p)^3 * (rev3 s).card,balance p⟩

variable {c δ : ℝ}
theorem flow_rate (s : Board n) :
    (flow n p).rate s =
    p^3 * ((isoV (U.net s)).card * bin3 (highV (U.net s)).card) := by
  exact congrArg (p^3 * ·) (count_choices s (highV (U.net s)))

theorem scale (hn : 0 < (n:ℝ)) : (c/n)^3 * (n:ℝ)^3 = c^3 := by field_simp

private theorem n_one (hn : 0 < (n:ℝ)) : 1 ≤ (n:ℝ) := by
  exact_mod_cast (show 1 ≤ n from (by exact_mod_cast hn : 0 < n))

theorem cap (hc : 0 < c) (hn : 0 < (n:ℝ)) (s : Board n) :
    (flow n (c/n)).rate s ≤ c^3 * n := by
  rw [flow_rate,← scale (c:=c) hn,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm ((isoV _).card:ℝ)]
  exact mul_le_mul (bin3_le _ (n_one hn)) (order_bound _) (by positivity) (by positivity)

theorem lower (hc : 0 < c) (hn : 0 < (n:ℝ)) (large : 4 ≤ δ*n)
    (hi : δ*n ≤ (isoV (U.net s)).card) (hw : δ*n ≤ (highV (U.net s)).card) :
    (c^3*δ^4/24)*n ≤ (flow n (c/n)).rate s := by
  rw [flow_rate,← scale (c:=c) hn]
  have d0 : 0 ≤ δ*n := by linarith
  have w : (δ*n)^3/24 ≤ bin3 (highV (U.net s)).card := by
    rw [bin3,show (δ*n)^3/24 = (δ*n)*(δ*n/2)*(δ*n/2)/6 by ring]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul _ (by linarith) (by positivity) (mul_nonneg (by positivity) (by linarith))
    exact mul_le_mul hw (by linarith) (by positivity) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul hi w (by positivity) (by positivity)) (by positivity : 0 ≤ ((c:ℝ)/n)^3))
  exact le_of_eq (by ring)

theorem change (hc : 0 < c) (hn : 0 < (n:ℝ)) (m : Mark n) (hm : m ∈ forward s) :
    |(flow n (c/n)).rate (move s m) - (flow n (c/n)).rate s| ≤ 2*c^3 := by
  obtain ⟨x,y,z,w⟩ := m
  obtain ⟨h,a,b,k,d,e⟩ := mem_fwd.mp hm
  have out : x ∉ highV (U.net s) := fun u => iso_out h (mem_high.mp u).1
  rw [move,flow_rate,flow_rate,triple_iso h a b k d e,triple_high h a b k d e,
      card_insert_of_notMem out,card_erase_of_mem h,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub (card_pos.mpr ⟨_,h⟩),Nat.cast_one,← mul_sub,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (c/n)^3),← scale (c:=c) hn,mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have i := order_bound (isoV (U.net s))
  have u : 1 ≤ ((highV (U.net s)).card:ℝ) := by
    exact_mod_cast (show 1 ≤ (highV (U.net s)).card from card_pos.mpr ⟨_,mem_high.mpr a⟩)
  have step := bin3_step u (order_bound _)
  have top := bin3_le (insert x (highV (U.net s))) (n_one hn)
  rw [card_insert_of_notMem out,Nat.cast_add,Nat.cast_one] at top
  have ip := Nat.cast_nonneg (α:=ℝ) (isoV (U.net s)).card
  have low := mul_nonneg ip (sub_nonneg.mpr step.1)
  have up := mul_le_mul i step.2 (sub_nonneg.mpr step.1) hn.le
  have bot := bin3_nonneg (highV (U.net s))
  have nn : 0 ≤ (n:ℝ)^3 := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem lost {T : Finset (Fin n)} {ε : ℝ} (hc : 0 < c) (hn : 0 < (n:ℝ)) (he : 0 < ε)
    (sub : T ⊆ highV (U.net s)) (ht : ((highV (U.net s)).card:ℝ) ≤ T.card + ε*n) :
    (flow n (c/n)).rate s - (c/n)^3*(choices s T).card ≤ c^3*ε*n := by
  rw [flow_rate,count_choices,← scale (c:=c) hn,← mul_sub,← mul_sub]
  have l : (T.card:ℝ) ≤ (highV (U.net s)).card := by exact_mod_cast card_le_card sub
  have e := (bin3_diff (n_one hn) (Nat.cast_nonneg _) l (order_bound _)).trans
    (mul_le_mul_of_nonneg_right (by linarith : ((highV (U.net s)).card:ℝ) - T.card ≤ ε*n)
      (sq_nonneg _))
  have u := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (isoV (U.net s)).card)).trans
      (mul_le_mul_of_nonneg_right (order_bound _) (by positivity))) (by positivity : 0 ≤ (c/n)^3)
  exact u.trans (le_of_eq (by ring))

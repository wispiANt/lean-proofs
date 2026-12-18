module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity.Basic

@[expose] public section

noncomputable section
namespace Bourin
set_option maxHeartbeats 1000000

def F (x w : ℝ) := x / (x+w)
def L (x w : ℝ) := w / (x+w)

/-- Finite nonnegative combinations of the two moments, supported in [0,u]. -/
inductive Mix (u : ℝ) : (ℝ → ℝ) → (ℝ → ℝ) → Prop
| atom (w : ℝ) (h : 0 ≤ w) (hu : w ≤ u) :
    Mix u (fun x => F x w) (fun x => F x w * L x w)
| add {H P J K} : Mix u H P → Mix u J K → Mix u (fun x => H x + J x) (fun x => P x + K x)
| scale {H P} (c : ℝ) : 0 ≤ c → Mix u H P → Mix u (fun x => c * H x) (fun x => c * P x)

def gain (x u v : ℝ) := v / u * ((x+u)/(x+v))

theorem Mix.step {u v : ℝ} {H P} (h : Mix u H P) (hu : 0 < u) (hv : u < v) :
    ∃ J K, Mix v J K ∧ ∀ x : ℝ, 0 < x →
      J x = gain x u v * H x ∧ K x = gain x u v * (P x + H x * (L x v - L x u)) := by
  induction h with
  | atom w hw hwu =>
    have vp := hu.trans hv
    have h₁ := sub_pos.mpr (hwu.trans_lt hv)
    have h₂ := sub_nonneg.mpr hwu
    have h₃ := sub_pos.mpr hv
    refine ⟨_, _, Mix.scale (v/u) (by positivity)
      (.add (.scale ((u-w)/(v-w)) (by positivity) (.atom w hw (hwu.trans hv.le)))
        (.scale ((v-u)/(v-w)) (by positivity) (.atom v (by linarith) le_rfl))), ?_⟩
    intro x hx
    dsimp [F,L,gain]
    constructor <;> field_simp <;> ring1
  | add _ _ ih ij =>
    obtain ⟨J,K,m,e⟩ := ih
    obtain ⟨A,B,n,f⟩ := ij
    refine ⟨_,_,m.add n, fun x hx => ?_⟩
    dsimp
    rw [(e x hx).1,(e x hx).2,(f x hx).1,(f x hx).2]
    constructor <;> ring1
  | scale c hc _ ih =>
    obtain ⟨J,K,m,e⟩ := ih
    refine ⟨_,_,Mix.scale c hc m, fun x hx => ?_⟩
    dsimp
    rw [(e x hx).1,(e x hx).2]
    constructor <;> ring1

/-- Packing ratios on [a,b] in the upper half of the unit interval.
The lower half will be reflected. -/
structure Pack (a b s q : ℝ) : Prop where
  lo : 1/2 ≤ a
  hi : b ≤ 1
  len : 0 ≤ s
  room : a+s ≤ b
  pos : 0 < q
  upper : a*q ≤ a+s
  lower : b ≤ (b-s)*q

theorem emptyPack {a b : ℝ} (ha : 1/2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Pack a b 0 1 := by constructor <;> linarith

theorem Pack.expand {a b s q c d : ℝ} (h : Pack a b s q)
    (hc : 1/2 ≤ c) (hca : c ≤ a) (hbd : b ≤ d) (hd : d ≤ 1) : Pack c d s q := by
  rcases h with ⟨_,_,hs,hr,hq,hu,hl⟩
  have : 1 ≤ q := by nlinarith
  constructor <;> nlinarith

theorem Pack.append {a b s q d : ℝ} (h : Pack a b s q)
    (hb : b ≤ d) (hd : d ≤ 1) : Pack a d (s+(d-b)) (q*(d/b)) := by
  rcases h with ⟨ha,_,hs,hr,hq,hu,hl⟩
  have bp : 0 < b := by linarith
  have dp : 0 < d := by linarith
  constructor
  · exact ha
  · exact hd
  · linarith
  · linarith
  · positivity
  · field_simp
    nlinarith
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right hl dp.le]

theorem Pack.prepend {a b s q c : ℝ} (h : Pack a b s q)
    (hc : 1/2 ≤ c) (hca : c ≤ a) : Pack c b (s+(a-c)) (q*(a/c)) := by
  rcases h with ⟨ha,hb,hs,hr,hq,hu,hl⟩
  have cp : 0 < c := by linarith
  have ap : 0 < a := by linarith
  constructor
  · exact hc
  · exact hb
  · linarith
  · linarith
  · positivity
  · field_simp
    linarith
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right hl cp.le,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hca) (show 0 ≤ b-s-a by linarith)) hq.le]

theorem pack_bound {a b c d s t q r : ℝ} (h : Pack a b s q) (g : Pack c d t r) :
    q/r ≤ 1+2*min (s+t) (1-(s+t)) := by
  have H := h.expand le_rfl h.lo h.hi le_rfl
  have G := g.expand le_rfl g.lo g.hi le_rfl
  have u : q ≤ 1+2*s := by linarith [H.upper]
  have v : 1 ≤ (1-t)*r := by linarith [G.lower]
  have m : q/r ≤ (1+2*s)*(1-t) := by
    rw [div_le_iff₀ g.pos]
    nlinarith [mul_le_mul_of_nonneg_left v (show 0 ≤ 1+2*s by linarith [h.len])]
  apply m.trans
  rcases min_choice (s+t) (1-(s+t)) with e|e <;> rw [e] <;>
    nlinarith [H.room,G.room,H.len,G.len]

def Fits (z B H P : ℝ) : Prop :=
  ∃ s t q r, Pack (max (1-z) (1/2)) 1 s r ∧ Pack (1/2) (max z (1/2)) t q ∧
    H = B^2 * (q/r) ∧ P = H*(s+t)

theorem Lmono {x : ℝ} (hx : 0 < x) {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) :
    L x u ≤ L x v := by
  have := hu.trans h
  unfold L
  field_simp
  nlinarith

theorem Lrange {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) :
    0 ≤ L x u ∧ L x u ≤ 1 := by
  unfold L
  constructor
  · positivity
  · field_simp
    linarith

theorem Fits.expand {z y B H P : ℝ} (h : Fits z B H P) (e : z ≤ y) (hy : y ≤ 1) :
    Fits y B H P := by
  obtain ⟨s,t,q,r,l,g,u,v⟩ := h
  exact ⟨s,t,q,r,l.expand (le_max_right ..) (max_le_max (sub_le_sub_left e 1) le_rfl) le_rfl le_rfl,
    g.expand le_rfl le_rfl (max_le_max e le_rfl) (max_le hy (by norm_num)),u,v⟩

theorem Fits.step {x u v B C H P : ℝ} (hx : 0 < x) (hu : 0 < u) (hv : u ≤ v)
    (h : Fits (L x u) B H P)
    (side : (v ≤ x ∧ C^2*u = B^2*v) ∨ (x ≤ u ∧ C = B)) :
    Fits (L x v) C (gain x u v * H) (gain x u v * (P + H * (L x v - L x u))) := by
  have vp := hu.trans_le hv
  have e := Lmono hx hu.le hv
  have mid : L x x = 1/2 := by unfold L; field_simp; ring1
  obtain ⟨s,t,q,r,l,g,f,p⟩ := h
  have rp := l.pos
  rcases side with ⟨a,b⟩|⟨a,rfl⟩
  · have y := (Lmono hx vp.le a).trans mid.le
    rw [max_eq_left (by linarith : 1/2 ≤ 1-L x u)] at l
    rw [max_eq_right (e.trans y)] at g
    unfold Fits
    rw [max_eq_left (by linarith : 1/2 ≤ 1-L x v),max_eq_right y]
    refine ⟨_,_,_,_, l.prepend (by linarith) (by linarith),g,?_,?_⟩
    · rw [f]
      have z : (1-L x u)/(1-L x v) = (x+v)/(x+u) := by
        have m : 0 < 1-L x v := by linarith
        rw [div_eq_div_iff m.ne' (by positivity)]
        unfold L
        field_simp
        ring1
      rw [z]
      unfold gain
      field_simp
      linear_combination -q*b
    · rw [p]; ring1
  · have y := mid.ge.trans (Lmono hx hx.le a)
    rw [max_eq_right (by linarith : 1-L x u ≤ 1/2)] at l
    rw [max_eq_left y] at g
    unfold Fits
    rw [max_eq_right (by linarith : 1-L x v ≤ 1/2),max_eq_left (y.trans e)]
    refine ⟨_,_,_,_,l,g.append e (Lrange hx vp.le).2,?_,?_⟩
    · rw [f]
      unfold gain L
      field_simp
    · rw [p]; ring1

def X (a b : ℝ) := (a*b)^2

theorem construction {n : ℕ} (a b : Fin n → ℝ) (ma : Monotone a) (mb : Monotone b)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (j : Fin n) :
    ∃ H P, Mix (X (a j) (b j)) H P ∧ ∀ i, let x := X (a i) (b i)
      Fits (L x (X (a j) (b j))) (b (min i j)) (H x) (P x) := by
  have xp : ∀ i, 0 < X (a i) (b i) := fun i => by
    unfold X; have := ha i; have := hb i; positivity
  have xm : Monotone (fun i => X (a i) (b i)) := fun i k h =>
    pow_le_pow_left₀ (mul_pos (ha i) (hb i)).le
      (mul_le_mul (ma h) (mb h) (hb i).le (ha k).le) _
  cases n
  · exact Fin.elim0 j
  induction j using Fin.induction with
  | zero =>
    refine ⟨_,_,Mix.scale (b 0 ^ 2) (sq_nonneg _) (.atom 0 le_rfl (xp 0).le),fun i => ?_⟩
    dsimp
    have h := Lrange (xp i) (xp 0).le
    refine ⟨0,0,1,1,emptyPack (le_max_right ..) (max_le (by linarith [h.1]) (by norm_num)) le_rfl,
      emptyPack le_rfl (le_max_right ..) (max_le h.2 (by norm_num)),?_,?_⟩ <;>
      simp [F,L,(xp i).ne']
  | succ j ih =>
    let k := j.castSucc
    let m := j.succ
    have km : k ≤ m := Fin.castSucc_le_succ j
    let u := X (a k) (b k)
    let v := X (a k) (b m)
    have up : 0 < u := xp k
    have uv : u ≤ v := pow_le_pow_left₀ (mul_pos (ha k) (hb k)).le
      (mul_le_mul_of_nonneg_left (mb km) (ha k).le) _
    have vm : v ≤ X (a m) (b m) := pow_le_pow_left₀ (mul_pos (ha k) (hb m)).le
      (mul_le_mul_of_nonneg_right (ma km) (hb m).le) _
    obtain ⟨H,P,h,e⟩ := ih
    have mono : ∀ {w H P}, Mix w H P → w ≤ X (a m) (b m) → Mix (X (a m) (b m)) H P := by
      intro w H P g hw
      induction g with
      | atom t ht tw => exact .atom t ht (tw.trans hw)
      | add _ _ r s => exact .add r s
      | scale c hc _ r => exact .scale c hc r
    have aux : ∃ J K, Mix v J K ∧ ∀ x : ℝ, 0 < x →
        J x = gain x u v * H x ∧ K x = gain x u v * (P x + H x * (L x v - L x u)) := by
      rcases uv.eq_or_lt with eq|lt
      · rw [← eq]
        exact ⟨H,P,h,fun x hx => by simp [gain,up.ne', (add_pos hx up).ne']⟩
      exact h.step up lt
    obtain ⟨J,K,g,f⟩ := aux
    refine ⟨J,K,mono g vm,fun i => ?_⟩
    dsimp
    rw [(f _ (xp i)).1,(f _ (xp i)).2]
    apply Fits.expand _ (Lmono (xp i) (up.le.trans uv) vm) (Lrange (xp i) (xp m).le).2
    apply Fits.step (xp i) up uv (e i)
    change _ ∧ b (min i m)^2*u = b (min i k)^2*v ∨ _ ∧ b (min i m) = b (min i k)
    by_cases hi : m ≤ i
    · left
      rw [min_eq_right hi,min_eq_right (km.trans hi)]
      exact ⟨vm.trans (xm hi), by unfold u v X; ring1⟩
    · have ik : i ≤ k := Fin.le_castSucc_iff.mpr (lt_of_not_ge hi)
      right
      rw [min_eq_left ik,min_eq_left (ik.trans km)]
      exact ⟨xm ik,rfl⟩

/-- The two column sums, individual costs and shared-vector cost. -/
structure Costs (c e f g : ℝ) : Prop where
  left : c + e ≤ 2
  right : f + g ≤ 2
  outer₁ : f ≤ 9/8
  outer₂ : e ≤ 9/8
  shared : c + g ≤ 4/3

private lemma estimates {p q r : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 < q) (hr : 0 < r) (eq : q*r = 1)
    (u : q ≤ 1+2*min p (1-p)) (v : r ≤ 1+2*min p (1-p)) :
    Costs ((1-p)*q) (p*q) ((1-p)*r) (p*r) := by
  let m := min p (1-p)
  have hm : 0 ≤ m := le_min hp (by linarith)
  have a : m ≤ p := min_le_left ..
  have b : m ≤ 1-p := min_le_right ..
  change q ≤ 1+2*m at u
  change r ≤ 1+2*m at v
  have bound : ∀ y : ℝ, 0 < y → y ≤ 1+2*m → (1-m)*y ≤ 9/8 := by
    intro y hy h
    nlinarith [sq_nonneg (m-1/4)]
  constructor
  · nlinarith
  · nlinarith
  · nlinarith [bound r hr v]
  · nlinarith [bound q hq u]
  · suffices ∀ y z : ℝ, z ≤ y → 0 < z → y*z = 1 → y ≤ 1+2*m →
        (1-m)*y + m*z ≤ 4/3 by
      rcases le_total r q with h|h
      · nlinarith [this q r h hr eq u]
      · nlinarith [this r q h hq (by rwa [mul_comm]) v]
    intro y z h hz he hy
    have one : z ≤ 1 := by nlinarith
    have t : m*z - m*(1-m) ≤ (1-m)*(1+2*m-y) := by
      have w : z-(1-m) ≤ 1+2*m-y := by
        have aux : (1+2*m)*(z-(1-m)) ≤ 1+2*m-y := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr one)]
        by_cases f : z ≤ 1-m
        · linarith
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left w hm]
    nlinarith [sq_nonneg (m-1/3)]

theorem Fits.cost {z B H P : ℝ} (h : Fits z B H P) (hb : 0 < B) :
    0 < H ∧ Costs ((H-P)*(1/B)^2) (P*(1/B)^2)
      ((H-P)*(B/H)^2) (P*(B/H)^2) := by
  obtain ⟨s,t,q,r,l,g,rfl,rfl⟩ := h
  have qp := g.pos
  have rp := l.pos
  have m := (l.expand le_rfl l.lo l.hi le_rfl).room
  have n := (g.expand le_rfl g.lo g.hi le_rfl).room
  have e := estimates (add_nonneg l.len g.len) (by linarith)
    (div_pos qp rp) (div_pos rp qp) (by field_simp) (by simpa [add_comm t s] using pack_bound g l)
    (pack_bound l g)
  refine ⟨by positivity, ?_⟩
  convert e using 1 <;> field_simp

end Bourin

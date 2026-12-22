module

public import KochNarayan.Count
public import KochNarayan.Deficit

@[expose] public section

namespace KN
open Finset
open scoped Classical
noncomputable section

lemma reverse_gap {a b r s k : ℤ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hr : 1 ≤ r)
    (h : r < s) (hk : 1 ≤ k) :
    H a b r s + (k-1)*(r-s) - s + min 2 (a-1) < best (a+b) (r+s) := by
  have e : F b a s r = H a b r s + (k-1)*(r-s)-s+(b+k-1)*(s-r) := by
    unfold F H; ring
  have u := F_le (a:=b) (b:=a) (r:=s) (s:=r) hb (by omega) (by omega) (by omega)
  rw [add_comm b a,add_comm s r] at u
  have p := mul_nonneg (show 0 ≤ b+k-2 by omega) (show 0 ≤ s-r by omega)
  by_cases bh : 2 ≤ b
  · have v := shifted (a:=b) (b:=a) (r:=s) (s:=r) bh (by omega) (by omega) hr
    rw [add_comm b a,add_comm s r] at v
    linarith [min_le_left 2 (a-1)]
  have eb : b = 1 := by omega
  subst b
  have v := F_le (a:=1) (b:=a) (r:=s+1) (s:=r-1) le_rfl (by omega) (by omega) (by omega)
  rw [add_comm 1 a,show s+1+(r-1)=r+s by ring] at v
  have l : F 1 a (s+1) (r-1) = F 1 a s r + 2*a-2-(s-r) := by unfold F H; ring
  linarith [min_le_right 2 (a-1)]

namespace Net
variable {V : Type} [Fintype V] (M : Net V)
def B (c : Bool) := best (M.a c + M.a (!c)) (M.r c + M.r (!c))
/-- Equality conditions when some shared vertex has positive net charge k. -/
def Hot (c : Bool) := M.r (!c) = 0 ∧ M.alpha c = 0 ∧ M.L c = 0 ∧
  2 ≤ M.a c ∧ ∀ x ∈ M.X c, M.k c x = M.a c
/-- Equality conditions when all k are nonpositive, oriented with r ≥ s. -/
def Cold (c : Bool) := M.a c = 1 ∧ M.r (!c) ≤ M.r c ∧ M.L c = M.alpha (!c) ∧
  ∀ y ∈ M.X (!c), M.k (!c) y = 0

lemma B_rev (c : Bool) : M.B (!c) = M.B c := by
  unfold B; rw [Bool.not_not,add_comm (M.a (!c)),add_comm (M.r (!c))]

lemma L_nn (c : Bool) : 0 ≤ M.L c :=
  (le_min (M.alpha_nn c) (M.alpha_nn (!c))).trans (M.L_min c)

variable {M} {c : Bool} {x : V}

lemma emptyX (ha : M.a c ≤ 1) : M.X c = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx; have := d2 hx; have := da hx; omega

lemma noCenters (ha : M.a c = 0) (hg : 2 ≤ M.a (!c)) :
    M.edges < M.N + M.B c := by
  have empty : M.A c = ∅ := by unfold a at ha; simp at ha; exact ha
  have f : M.r c = 0 := by simp [r,alpha,empty,emptyX (show M.a c ≤ 1 by omega)]
  have u : M.K (!c) ≤ (M.a (!c)-1)*M.r (!c) := by
    have h := sum_le_sum (s:=M.X (!c)) (f:=fun x => M.k (!c) x - 1)
      (g:=fun _ => M.a (!c)-1) fun w hw => sub_le_sub ((M.kd _ w).trans (da hw)) le_rfl
    rw [mass] at h
    unfold K r
    nlinarith [mul_nonneg (show 0 ≤ M.a (!c)-1 by omega) (M.alpha_nn (!c))]
  have v : M.K c = 0 := by simp [K,emptyX (show M.a c ≤ 1 by omega)]
  have t := M.accounting c
  rw [ha,f,v] at t
  unfold B
  rw [ha,f,zero_add,zero_add]
  unfold H at t
  have b := base_le (M.a (!c)) (M.r (!c))
  unfold base at b
  nlinarith [M.L_nn c,mul_nonneg (show 0 ≤ M.a (!c)-1 by omega) (M.r_nn (!c))]

lemma cold_bound (ha : 1 ≤ M.a c) (hb : 1 ≤ M.a (!c)) (h : M.r (!c) ≤ M.r c)
    (l : ∀ x ∈ M.X c, M.k c x ≤ 0) (r : ∀ y ∈ M.X (!c), M.k (!c) y ≤ 0) :
    M.edges ≤ M.N + M.B c ∧ (M.edges = M.N + M.B c → 0 < M.r c + M.r (!c) → M.Cold c) := by
  have nn := M.r_nn c
  have nn' := M.r_nn (!c)
  have z : ∀ b, (∀ x ∈ M.X b, M.k b x ≤ 0) → M.K b ≤ -((M.X b).card : ℤ) := by
    intro b u
    unfold K; rw [sum_sub_distrib,mass,mul_one]
    have := sum_nonpos u; omega
  have h₁ := z c l
  have h₂ := z (!c) r
  have h₃ : M.r (!c) ≤ M.L c + (M.X c).card + (M.X (!c)).card := by
    have := M.L_min c; unfold Net.r at *; omega
  have e := M.accounting c
  have u := F_le ha hb nn nn'
  have p := mul_nonneg (show 0 ≤ M.a c-1 by omega) (sub_nonneg.mpr h)
  unfold F at u
  unfold B
  refine ⟨by linarith,?_⟩
  intro eq pos
  have a1 : M.a c = 1 := by
    by_contra n
    by_cases y : M.r (!c) = 0
    · have q := mul_pos (show 0 < M.a c-1 by omega)
        (show 0 < M.r c-M.r (!c) by omega)
      linarith
    have v := shifted (show 2 ≤ M.a c by omega) hb nn (show 1 ≤ M.r (!c) by omega)
    unfold F at v; linarith [show 2 ≤ M.a c by omega]
  have em := emptyX a1.le
  rw [em,card_empty] at h₁
  have t : M.r (!c) = M.alpha (!c) + (M.X (!c)).card := rfl
  rw [em,card_empty] at h₃
  have k : M.K (!c) = -((M.X (!c)).card : ℤ) := by linarith
  refine ⟨a1,h,by norm_num at h₃ h₁; linarith,?_⟩
  unfold K at k
  rw [sum_sub_distrib,mass,mul_one] at k
  intro y hy
  have := vanish (f:=fun w => -M.k (!c) w) (s:=M.X (!c)) (fun w hw => neg_nonneg.mpr (r w hw))
    (by rw [sum_neg_distrib]; omega) hy
  exact neg_eq_zero.mp this

lemma hot_bound (hb : 1 ≤ M.a (!c)) (hx : x ∈ M.X c) (pos : 1 ≤ M.k c x)
    (top : ∀ w ∈ M.X c, M.k c w ≤ M.k c x) :
    M.edges ≤ M.N + M.B c ∧ (M.edges = M.N + M.B c → M.Hot c) := by
  have ha := (d2 hx).trans (da hx)
  have ka := (M.kd c x).trans (da hx)
  have hr : 1 ≤ M.r c := by
    have := card_pos.mpr (show (M.X c).Nonempty from ⟨x,hx⟩)
    have := M.alpha_nn c; unfold r; omega
  have hs := M.r_nn (!c)
  have t := deficit hx pos top
  have u := M.accounting c
  have v : M.K (!c) ≤ -M.k c x * (M.X (!c)).card := by
    have h := sum_le_sum (s:=M.X (!c)) (f:=fun y => M.k (!c) y-1)
      (g:=fun _ => -M.k c x) (fun y hy => by (try dsimp only); have := k_pair hx hy; omega)
    rw [mass,mul_comm] at h
    exact h
  have ex : M.slack c x + M.K c = M.L c + (M.X c).card*(M.k c x-1) := by
    unfold slack K; rw [sum_sub_distrib,sum_sub_distrib,mass,mass]; ring
  have key : M.edges ≤ M.N + H (M.a c) (M.a (!c)) (M.r c) (M.r (!c)) +
      (M.k c x-1)*(M.r c-M.r (!c))-M.r (!c)-(M.k c x-1)*M.alpha c+M.cap c := by
    unfold r at u ⊢; linarith
  have nn := mul_nonneg (show 0 ≤ M.k c x-1 by omega) (M.alpha_nn c)
  have cp : M.cap c ≤ min 2 (M.a c-1) := by unfold cap; split_ifs <;> omega
  by_cases h : M.r c < M.r (!c)
  · have g := reverse_gap ha hb hr h pos
    unfold B; constructor <;> intros <;> linarith
  have mul := mul_le_mul_of_nonneg_right (sub_le_sub ka (le_refl (1:ℤ)))
    (show 0 ≤ M.r c - M.r (!c) by omega)
  by_cases zero : M.r (!c) = 0
  · have z : M.cap c = 0 := by rw [cap,if_pos zero]
    have f := F_le (show 1 ≤ M.a c by omega) hb (M.r_nn c) hs
    unfold F at f
    unfold B
    refine ⟨by linarith,?_⟩
    intro eq
    have k : M.k c x = M.a c := by
      by_contra n
      have := mul_pos (show 0 < M.a c-M.k c x by omega)
        (show 0 < M.r c-M.r (!c) by omega)
      linarith
    have al : M.alpha c = 0 := by
      by_contra n
      have := mul_pos (show 0 < M.k c x-1 by omega)
        (show 0 < M.alpha c by have := M.alpha_nn c; omega)
      linarith
    have sl : M.slack c x ≤ 0 := by
      have er : M.r c = (M.X c).card := by rw [r,al,zero_add]
      have es : ((M.X (!c)).card : ℤ) = 0 := by
        have := M.alpha_nn (!c); unfold r at zero; omega
      rw [es,mul_zero] at v
      rw [← er] at ex
      rw [k] at ex
      linarith [congrArg (fun z => (M.a c-1)*z) zero]
    have nn' : ∀ w ∈ M.X c, 0 ≤ M.k c x-M.k c w := fun w hw => sub_nonneg.mpr (top w hw)
    have sn := sum_nonneg nn'
    have ln := M.L_nn c
    unfold slack at sl
    exact ⟨zero,al,by omega,ha,fun w hw => by have := vanish nn' (by omega) hw; omega⟩
  have f := shifted ha hb (M.r_nn c) (show 1 ≤ M.r (!c) by omega)
  unfold F at f; unfold B
  have : M.cap c < 2*(M.a c-1) := by omega
  constructor <;> intros <;> linarith

variable (M)
lemma analysis (hg : 2 ≤ (M.D.card : ℤ)) :
    M.edges ≤ M.N + M.B false ∧
    (M.edges = M.N + M.B false → 0 < M.r false + M.r true →
      ∃ c, 1 ≤ M.a c ∧ 1 ≤ M.a (!c) ∧ (M.Hot c ∨ M.Cold c)) := by
  have sz := M.sizeA false
  simp only [Bool.not_false] at sz
  have br : M.B true = M.B false := M.B_rev false
  have az : ∀ c, 0 ≤ M.a c := fun c => by unfold a; omega
  by_cases a : M.a false = 0
  · have := noCenters a (by simp; omega)
    exact ⟨this.le,fun e => (this.ne e).elim⟩
  by_cases b : M.a true = 0
  · have u := noCenters b (by simp; omega)
    rw [br] at u
    exact ⟨u.le,fun e => (u.ne e).elim⟩
  have pos : ∀ c, 1 ≤ M.a c := by intro c; have := az c; cases c <;> omega
  have be : ∀ c, M.B c = M.B false := by intro c; cases c; rfl; exact br
  by_cases hot : ∃ c, ∃ x ∈ M.X c, 1 ≤ M.k c x
  · obtain ⟨c,y,hy,ky⟩ := hot
    obtain ⟨x,hx,h⟩ := exists_max_image (M.X c) (M.k c) ⟨y,hy⟩
    have u := hot_bound (pos (!c)) hx (ky.trans (h _ hy)) h
    rw [be] at u
    exact ⟨u.1,fun e _ => ⟨c,pos _,pos _,.inl (u.2 e)⟩⟩
  push Not at hot
  have cold : ∀ c, ∀ x ∈ M.X c, M.k c x ≤ 0 :=
    fun c x hx => by have := hot c x hx; omega
  obtain ⟨c,hc⟩ : ∃ c, M.r (!c) ≤ M.r c := by
    rcases le_total (M.r true) (M.r false) with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  have u := cold_bound (pos c) (pos (!c)) hc (cold c) (cold (!c))
  rw [be] at u
  exact ⟨u.1,fun e p => ⟨c,pos _,pos _,.inr (u.2 e (by cases c <;> simp <;> omega))⟩⟩

def total (n g : ℤ) := n-g + best g (n-3*g)

theorem upper (hg : 2 ≤ (M.D.card : ℤ)) :
    M.edges ≤ total (Fintype.card V) M.D.card := by
  have h := (M.analysis hg).1
  rwa [B,sizeA,params] at h

theorem feasible : 3*(M.D.card : ℤ) ≤ Fintype.card V := by
  have := M.params false
  have := M.r_nn false
  have := M.r_nn (!false)
  omega

end Net
end
end KN

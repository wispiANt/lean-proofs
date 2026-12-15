module
public import Fusible.CGrid

@[expose] public section
namespace FusibleNumber.TheoremC.Barrier
open GapA2 Cell
noncomputable section

def cap (X : ℚ) (k : ℕ) := X+1-1/2^k

private theorem termHeight {f : ℚ} (hf : IsFusible f) (ft : f<2) {k : ℕ}
    (lo : 2-1/2^k < f) : 2*k+2 ≤ hmax f := by
  have u : (1:ℚ)/2^k ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  obtain ⟨K,N,odd,rep⟩ := UpperDigits.isDy_two_sub hf (by linarith) ft
  have hn : 0<N := by omega
  have p : (N:ℚ)*2^k < 2^K := by
    have e : (N:ℚ)/2^K < 1/2^k := by linarith
    simpa using (div_lt_div_iff₀ (by positivity) (by positivity)).mp e
  have pp : N*2^k < 2^K := by exact_mod_cast p
  have loglt : Nat.log 2 N + k < K := by
    have h := Nat.mul_le_mul_right (2^k) (Nat.pow_log_le_self 2 hn.ne')
    rw [← Nat.pow_add] at h
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (h.trans_lt pp)
  by_cases eq : N=1
  · subst N
    have e : f=2-1/2^K := by push_cast at rep; linarith
    rw [e,lemmaH_pow]; omega
  · have pc := UpperRange.pc_lt_pow (Nat.log 2 N+1) N (Nat.lt_pow_succ_log_self (by decide) _)
    have := lemmaH hf K N odd (by omega) rep
    omega

theorem spec {v x y : ℚ} {n : ℕ} (iv : InIv x y v n) : base v=x ∧ idx v=n := by
  obtain ⟨_,_,_,_,_,_,_,hd,_,hx0,_,_,lo,hi⟩ := iv_facts iv
  have v1 : 1≤v := by linarith
  have bs := base_spec v1
  have bx : IsBase v x := ⟨iv.1,by linarith,fun w hw hwv => by
    by_contra! bad; exact iv.2.2.2.1 w hw ⟨bad,by linarith [iv.2.2.1]⟩⟩
  have eq := le_antisymm (bx.2.2 _ bs.1 bs.2.1) (bs.2.2 _ bx.1 bx.2.1)
  refine ⟨eq,?_⟩
  have hy := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
  change y=x+gapOf x at hy
  have vI := strip_spec v1
  rw [eq,← hy] at vI
  have mono : Monotone (edge x y) := by
    intro i j h; unfold edge; apply sub_le_sub_left
    exact div_le_div_of_nonneg_left (by linarith [iv.2.2.1]) (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  rcases lt_trichotomy (idx v) n with h|h|h
  · exact False.elim ((not_lt_of_ge ((mono h).trans iv.2.2.2.2.1)) vI.2.2.2.2.2)
  · exact h
  · exact False.elim ((not_lt_of_ge ((mono h).trans vI.2.2.2.2.1)) iv.2.2.2.2.2)

theorem edgeIv {X : ℚ} (hx : IsFusible X) (n : ℕ) :
    InIv X (X+gapOf X) (edge X (X+gapOf X) n) n := by
  have gp := gapOf_pos X
  refine ⟨hx,(succ_eq hx).1,by linarith,(succ_eq hx).2,le_rfl,?_⟩
  unfold edge; rw [add_sub_cancel_left,pow_succ,← div_div]; linarith [div_pos gp (show (0:ℚ)<2^n by positivity)]

theorem imageEdge {X : ℚ} (hx : IsFusible X) (n : ℕ) :
    T (edge X (X+gapOf X) n) = cap X (hmax X+1+n) := by
  rw [T_eq (edgeIv hx n)]; unfold partner edge cap gapOf
  rw [add_sub_cancel_left,pow_add]; ring

theorem capEdge {X : ℚ} (hx : IsFusible X) (xp : 0<X) {k : ℕ} (hk : hmax X<k) :
    ∃ Y n, IsFusible Y ∧ cap X k = edge Y (Y+gapOf Y) n := by
  by_cases hs : IsSucc X
  · obtain ⟨Y,hy,eq⟩ := hs
    have hh : hmax X=hmax Y+1 := eq ▸ hmax_succ hy
    let n := k-(hmax Y+1)
    have kn : k=hmax Y+1+n := by dsimp [n]; omega
    refine ⟨Y,n,hy,?_⟩
    unfold cap edge; rw [eq,add_sub_cancel_left,kn,pow_add]; unfold gapOf; ring
  · let Y := X-1/2^k
    have hy : IsFusible Y := EnxLimit.limit_sub_grid hx xp hs (Splits.gridF hx hk.le)
    exact ⟨Y,0,hy,by unfold cap edge Y; ring⟩

/-- Moving above the bottom at the same base moves strictly above its image,
including when the moving point changes strip. -/
private theorem same {f Y : ℚ} (f1 : 1≤f) (b : base f=Y) (n : ℕ)
    (lt : edge Y (Y+gapOf Y) n < f) : cap Y (hmax Y+1+n) < T f := by
  have iv := strip_spec f1; rw [b] at iv
  have gp := gapOf_pos Y
  have mn : n ≤ idx f := by
    by_contra! bad
    have d := Splits.div_pow_le gp.le (show idx f+1 ≤ n by omega)
    have hi := iv.2.2.2.2.2
    unfold edge at lt; rw [add_sub_cancel_left] at hi lt; linarith
  have lo := iv.2.2.2.2.1
  have id : T f = Y+1-gapOf Y/2^(idx f) + 2*(f-edge Y (Y+gapOf Y) (idx f)) := by
    rw [T_eq iv]; unfold edge partner; ring
  have c : cap Y (hmax Y+1+n) = Y+1-gapOf Y/2^n := by unfold cap gapOf; rw [pow_add]; ring
  rw [c,id]; rcases mn.eq_or_lt with e|e
  · rw [e] at lt; rw [e]; linarith
  · have pw : (2:ℚ)^n < 2^(idx f) := pow_lt_pow_right₀ (by norm_num) e
    have d := div_lt_div_of_pos_left gp (show (0:ℚ)<2^n by positivity) pw
    change edge Y (Y+gapOf Y) (idx f) ≤ f at lo; linarith

private theorem stepData {q v : ℚ} (ih : IH q) (hv : IsFusible v) (vl : v<q) (v2 : 2≤v) :
    IsFusible (T v) ∧ T v<v ∧ depth v=depth (T v)+1 ∧ weight v=weight (T v) := by
  have v1 : 1≤v := by linarith
  have hm := (ih v hv vl _ _ _ (strip_spec v1)).1
  change IsFusible (T v) at hm
  have lt := T_lt v1
  have hd := depth_step v2 (smaller_orbit ih _ hm (lt.trans vl)).1
  exact ⟨hm,lt,hd,by simp only [weight,hd,orbit]⟩

/-- If the terminal is lighter, an operand confined below the frame top is
on the lower side of the endpoint AND takes no more steps. In the gap
between bases the moving orbit can spend several steps in the same band. -/
theorem lighter {q : ℚ} (ih : IH q) (D : ℕ) : ∀ {f X : ℚ} {k : ℕ}, depth f=D →
    IsFusible f → f<q → IsFusible X → 1≤X → hmax X<k → cap X k<q → f<X+1 →
    weight f < weight (cap X k) → f ≤ cap X k ∧ depth f ≤ depth (cap X k) := by
  induction D using Nat.strong_induction_on with
  | _ D rec =>
    intro f X k dF hf fq hx X1 hk rq ft light
    let r := cap X k
    have hr : IsFusible r := window hx k
    have gX := Splits.gridF hx hk.le
    by_cases r2 : 2≤r
    swap
    · have Xeq : X=1 := by
        by_contra! ne
        have := EnxLimit.gStep (EnxLimit.gOne k) gX (lt_of_le_of_ne X1 (Ne.symm ne))
        dsimp [r,cap] at r2; linarith
      subst X
      have f2 : f<2 := by linarith
      have er : cap 1 k = 2-1/2^k := by unfold cap; ring
      have rlo : cap 1 k < 2 := by rw [er]; linarith [show (0:ℚ)<1/2^k by positivity]
      refine ⟨?_,by simp [depth_low f2]⟩
      by_contra! bad
      rw [er] at bad
      have hh := termHeight hf f2 bad
      simp only [weight,depth_low f2,depth_low rlo,orbit] at light
      rw [er,lemmaH_pow] at light
      omega
    by_cases f2 : f<2
    · exact ⟨(f2.le.trans r2),by simp [depth_low f2]⟩
    obtain ⟨tf,tlt,td,tw⟩ := stepData ih hf fq (le_of_not_gt f2)
    obtain ⟨tr,rlt,rd,rwgt⟩ := stepData ih hr rq r2
    obtain ⟨Y,n,hy,re⟩ := capEdge hx (by linarith) hk
    have bs := base_spec (show 1≤f by linarith)
    have br := base_spec (show 1≤r by linarith)
    have rspec := spec (edgeIv hy n)
    change r = _ at re
    rw [←re] at rspec
    have Yr : 1≤Y := rspec.1 ▸ br.2.2 _ R2.one_fus (by linarith)
    have child : T r = cap Y (hmax Y+1+n) := re ▸ imageEdge hy n
    have win := (descent_value (strip_spec (show 1≤f by linarith))).2.2.2.1
    change InW (base f) (T f) at win
    change weight f < weight r at light
    by_cases byOrder : base f ≤ Y
    · have top : T f < Y+1 := by linarith [win.2]
      obtain ⟨small,steps⟩ := rec (depth (T f)) (by omega) rfl tf (tlt.trans fq) hy Yr
        (show hmax Y<hmax Y+1+n by omega) (child ▸ rlt.trans rq) top (by rwa [←child,←tw,←rwgt])
      rw [←child] at small steps
      refine ⟨?_,by change depth f ≤ depth r; omega⟩
      by_contra! above
      change r<f at above
      have yb := bs.2.2 Y hy (by rw [rspec.1] at br; linarith [br.2.1])
      have eq := le_antisymm byOrder yb
      have more := same (show 1≤f by linarith) eq n (re ▸ above)
      rw [←child] at more; exact (not_lt_of_ge small) more
    · have yF := lt_of_not_ge byOrder
      have low : X-1/2^k < base f := by
        by_contra! no
        have le := br.2.2 _ bs.1 (by dsimp [r,cap]; linarith)
        rw [rspec.1] at le; linarith
      have hi : base f<X := by linarith [bs.2.1]
      have kk : k ≤ hmax (base f) := by
        by_contra! h
        have := EnxLimit.gStep (Splits.gridF bs.1 h.le) gX hi; linarith
      have sep := EnxLimit.gStep (EnxLimit.gUp (EnxLimit.gSub gX (EnxLimit.gPow k k le_rfl)) kk)
        (Splits.gridF bs.1 le_rfl) low
      rw [←Splits.two_gap] at sep
      obtain ⟨small,_⟩ := rec (depth (T f)) (by omega) rfl tf (tlt.trans fq) hx X1 hk rq
        (by linarith [win.2]) (tw ▸ light)
      dsimp only [cap] at small
      linarith [win.1]

end
end FusibleNumber.TheoremC.Barrier

module

public import Fusible.LowRows

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell
noncomputable section

private abbrev D (v : ℚ) (n : ℕ) : ℚ := gapOf v / 2^n
private theorem dp (v : ℚ) (n : ℕ) : 0 < D v n :=
  div_pos (gapOf_pos v) (by positivity)
private theorem dnext (v : ℚ) (n : ℕ) : D v (n+1) = D v n / 2 := by
  unfold D; rw [pow_succ]; ring
private theorem dle (v : ℚ) {i j : ℕ} (h : i ≤ j) : D v j ≤ D v i :=
  Splits.div_pow_le (gapOf_pos v).le h
private theorem d_bit (v : ℚ) (n : ℕ) : D v n = FusibleNumber.Theorem6.bit (hmax v+1+n) :=
  (Splits.pw_add (hmax v+1) n).symm
private theorem sjD (v : ℚ) (n : ℕ) : Splits.sj v (n+1) = Z v - D v n := by
  rw [Splits.sj_c, d_bit, show hmax v+(n+1)=hmax v+1+n by omega]
private theorem d_zero (v : ℚ) : D v 0 = gapOf v := by simp [D]
private theorem d_one (v : ℚ) : D v 1 = gapOf v/2 := by simp [D]
private theorem edge_agree (v : ℚ) (n : ℕ) : FusibleNumber.Theorem6.edge v n = edge v (S v) n :=
  (edges v n).symm
private theorem half_gap (v : ℚ) : gapOf v ≤ 1/2 := Splits.inv_pow_le_half (by omega)
private theorem ref_eq (v b : ℚ) (n : ℕ) : partner v (S v) b n = 2*b-1-(Z v-D v n) := by
  rw [FusibleNumber.Theorem6.partner_eq, d_bit]

-- The index-zero mate transports a formal reference to a limit. In the successor
-- branch the new index-zero mate is the old reference's image; it is still below q.
private theorem zero_ref {q : ℚ} (ih : IH q) {v : ℚ} (hv : IsFusible v) (v1 : 1 ≤ v)
    {n : ℕ} {X : ℚ} (x0 : 0 < X) (xH : X < D v (n+1))
    (bf : IsFusible (S v+1-D v (n+1)-X)) (bl : S v+1-D v (n+1)-X < q) : Limit (v+1-X) := by
  suffices key : ∀ s : {t : ℚ // IsFusible t}, 1 ≤ s.val → ∀ n X, 0 < X → X < D s.val (n+1) →
      IsFusible (S s.val+1-D s.val (n+1)-X) → S s.val+1-D s.val (n+1)-X < q → Limit (s.val+1-X) from
    key ⟨v,hv⟩ v1 n X x0 xH bf bl
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro v1 n X x0 xH bf bl
    let v := s.val
    have hv : IsFusible v := s.property
    change 1 ≤ v at v1
    let b := S v+1-D v (n+1)-X
    let t := v+1-2*X
    change IsFusible b at bf
    change b < q at bl
    have he := dnext v n
    have biv : InIv v (S v) b n := FusibleNumber.Theorem6.iv_of_edges hv
      (by change S v+1-D v n ≤ b; dsimp only [b]; linarith)
      (by change b < S v+1-D v (n+1); dsimp only [b]; linarith)
    have te : partner v (S v) b n = t := by rw [ref_eq]; dsimp only [b,t,S,Z]; linarith
    have tf := te ▸ (ih b bf bl _ _ _ biv).1
    have tg : t < q := by
      have h := dle v (i := 0) (j := n+1) (by omega)
      rw [d_zero] at h
      dsimp only [b,t,S] at bl ⊢
      linarith
    have valid : |v-t|<1 := by
      have h := dle v (i := 1) (j := n+1) (by omega)
      rw [d_one] at h
      rw [abs_lt]; dsimp only [t]; constructor <;> linarith [half_gap v]
    have re : (v+t+1)/2 = v+1-X := by dsimp [t]; ring
    have rf := re ▸ IsFusible.fuse v t hv tf valid
    by_cases vn : IsSucc v
    swap
    · exact ⟨rf, by dsimp [t] at tf; linarith [tf.nonneg], re ▸ R2.limit_fuse_ns hv (by linarith) vn tf valid⟩
    obtain ⟨p,hp,ve⟩ := vn
    change v = S p at ve
    have pv : p < v := by rw [ve]; dsimp only [S]; linarith [gapOf_pos p]
    have p1 := FusibleNumber.Theorem6.limit_le_pred ⟨R2.one_fus, R2.one_lim⟩ hp
      (show 1 ≤ S p by rwa [← ve])
    let r := v+1-X
    have gh : gapOf v = gapOf p / 2 := SE1.gap_half (ve.symm ▸ hmax_succ hp)
    have xsmall : X < gapOf p/2 := by
      have h := dle v (i := 0) (j := n+1) (by omega)
      rw [d_zero] at h
      linarith
    have bounds : p+1 ≤ r ∧ r < S p+1 := by dsimp only [r]; rw [ve]; dsimp only [S]; constructor <;> linarith
    have bp : IsBase r p := ⟨hp, by linarith [bounds.1], fun k hk kr => by
      by_contra! h
      have kp : k < S p := by linarith [bounds.2]
      exact (succ_eq hp).2 k hk ⟨h, kp⟩⟩
    have eq := FusibleNumber.Theorem6.base_unique (base_spec (by linarith [bounds.1] : 1 ≤ r)) bp
    have iv := strip_spec (by linarith [bounds.1] : 1 ≤ r)
    rw [eq] at iv
    let j := idx r
    have lo : edge p (S p) j ≤ r := iv.2.2.2.2.1
    have hi : r < edge p (S p) (j+1) := iv.2.2.2.2.2
    by_cases bot : r = edge p (S p) j
    · change Limit r
      rw [bot, ← edge_agree]
      exact FusibleNumber.Theorem6.edge_limit hp (by linarith) j
    have jpos : 1 ≤ j := by
      by_contra! h
      have jj : j = 0 := by omega
      rw [jj, edges] at hi
      change r < S p+1-D p 1 at hi
      rw [d_one] at hi
      dsimp only [r] at hi
      rw [← ve] at hi
      linarith
    have rl : edge p (S p) j < r := lt_of_le_of_ne lo (Ne.symm bot)
    let Y := 2*X-D p j
    have e1 : 0 < Y := by
      rw [edges] at hi
      change r < S p+1-D p (j+1) at hi
      rw [dnext, ← ve] at hi
      dsimp [Y,r] at hi ⊢
      linarith
    have e2 : Y < D p ((j-1)+1) := by
      rw [show j-1+1=j by omega]
      rw [edges] at rl
      change S p+1-D p j < r at rl
      rw [← ve] at rl
      dsimp [Y,r] at rl ⊢
      linarith
    have b_eq : S p+1-D p ((j-1)+1)-Y = t := by
      rw [show j-1+1=j by omega, ← ve]; dsimp only [Y,t]; ring
    have lim : Limit (p+1-Y) := rec ⟨p,hp⟩ pv p1 (j-1) Y e1 e2 (b_eq.symm ▸ tf) (b_eq.symm ▸ tg)
    have pe : partner p (S p) r j = p+1-Y := by
      rw [ref_eq]; dsimp only [r,Y,Z]; rw [ve]; dsimp only [S]; ring
    change Limit r
    exact (FusibleNumber.Theorem6.Interior.step hp (by linarith)
      (show FusibleNumber.Theorem6.edge p j < r by rwa [edge_agree])
      (show r < FusibleNumber.Theorem6.edge p (j+1) by rwa [edge_agree])).inverse_limit (pe.symm ▸ lim)

private theorem upper_ref {q v : ℚ} (ih : IH q) (hv : IsFusible v) (v1 : 1 ≤ v)
    {n j : ℕ} (hj : 1 ≤ j) (jn : j < n+1) {X : ℚ} (x0 : 0 < X) (xH : X < D v n)
    (bf : IsFusible (v+1+D v (j-1)-D v n-X)) (bl : S v+1-D v n-X < q) : Limit (v+1-X) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  apply zero_ref ih hv v1 x0 xH _ bl
  by_cases h : j=1
  · subst j
    rw [show (1:ℕ)-1=0 by decide, d_zero] at bf
    convert bf using 1
    dsimp only [S]; ring
  let B := v+1+D v (j-1)-D v (k+1)-X
  change IsFusible B at bf
  have small : D v (j-1) ≤ D v 1 := dle v (by omega)
  have large : D v k ≤ D v (j-1) := dle v (by omega)
  rw [← show 2 * D v (k+1) = D v k by rw [dnext]; ring] at large
  have b_bounds : v+1 < B ∧ B < v+1+D v 1 := by
    dsimp only [B]; constructor <;> linarith [dp v (k+1)]
  have win0 {b : ℚ} (hb : v+1 ≤ b) (hhi : b < v+1+D v 1) : InIv v (S v) b 0 := by
    apply FusibleNumber.Theorem6.iv_of_edges hv
    · rwa [FusibleNumber.Theorem6.edge_zero]
    · change b < v+gapOf v+1-D v 1
      rw [d_one] at hhi ⊢
      linarith
  have below {b : ℚ} (hb : b ≤ v+1+D v 1-D v (k+1)-X) : b < q := by
    have h := dle v (i := 0) (j := 1) (by omega)
    rw [d_zero] at h
    dsimp only [S] at bl
    linarith
  have swap {b a : ℚ} (hb : IsFusible b) (hlt : b < q) (hb₀ : v+1 ≤ b) (hb₁ : b < v+1+D v 1)
      (ha : IsFusible a) (ha₀ : S v ≤ a) (ha₁ : a ≤ Z v) :
      IsFusible (b+(a-S v)/2) := by
    let t := partner v (S v) b 0
    have tf : IsFusible t := (ih b hb hlt _ _ _ (win0 hb₀ hb₁)).1
    have te : t = 2*b-1-S v := by dsimp only [t]; rw [ref_eq, d_zero]; dsimp only [Z,S]; ring
    have d1 := d_one v
    have va : |a-t| < 1 := by
      rw [abs_lt, te]
      dsimp only [S, Z] at ha₀ ha₁ ⊢
      constructor <;> linarith [half_gap v]
    have eq : (a+t+1)/2 = b+(a-S v)/2 := by rw [te]; ring
    exact eq ▸ IsFusible.fuse a t ha tf va
  let a := Splits.sj v (j-1)
  have aeq : a = Z v-D v (j-2) := by
    change Splits.sj v (j-1) = _
    rw [← sjD, show j-2+1=j-1 by omega]
  have aa : S v ≤ a := by
    rw [aeq]; have h := dle v (i := 0) (j := j-2) (by omega); rw [d_zero] at h
    dsimp only [S, Z]; linarith
  have az : a ≤ Z v := by rw [aeq]; linarith [dp v (j-2)]
  have be : B+(a-S v)/2 = v+1+D v 1-D v (k+1)-X := by
    rw [aeq]
    have d := dnext v (j-2)
    rw [show j-2+1=j-1 by omega] at d
    have d1 := d_one v
    dsimp only [B, S, Z]; linarith
  have f1 := be ▸ swap bf (below (by dsimp [B]; linarith)) b_bounds.1.le b_bounds.2
    (Splits.sj_fus hv (j-1)).1 aa az
  have b1bounds : v+1 ≤ v+1+D v 1-D v (k+1)-X ∧
      v+1+D v 1-D v (k+1)-X < v+1+D v 1 := by constructor <;> linarith [dp v (k+1)]
  have oo : S v ≤ Z v := by dsimp only [S,Z]; linarith [gapOf_pos v]
  have last := swap f1 (below le_rfl) b1bounds.1 b1bounds.2 (SE1.runlim_ns hv).1 oo le_rfl
  convert last using 1
  have d1 := d_one v
  dsimp only [S,Z]; linarith

/-- Earlier-run strictness at every base v ≥ 1. Raising stays inside the window;
all mates and all recursive calls are strictly below the original parent. -/
theorem earlierRun : EarlierRunStep := by
  intro q hq ih v y n v1 iv a b j sp ab hj jn ae tall
  have hv := iv.1
  have ye : y = S v := succ_unique hv iv.2.1 iv.2.2.1 iv.2.2.2.1
  subst y
  have piv := raised_iv hq (by linarith) iv
  have lo : edge v (S v) n ≤ q := iv.2.2.2.2.1
  have hi : S q < edge v (S v) (n+1) := piv.2.2.2.2.2
  rw [edges] at lo hi
  have gsmall : gapOf q < D v (n+1) := by
    have d := dnext v n
    change S v+1-D v n ≤ q at lo
    change q+gapOf q < S v+1-D v (n+1) at hi
    linarith
  have ja : hmax a + 1 < hmax q := by
    rw [ae, (Splits.sj_fus hv j).2]
    by_contra! h
    have g := FusibleNumber.Theorem6.bit_le (show hmax q+1 ≤ hmax v+1+(n+1) by omega)
    rw [← d_bit] at g
    exact (not_le_of_gt gsmall) g
  have bt : hmax b + 1 = hmax q := by omega
  have db : gapOf b = 2*gapOf q := SE1.gap_two bt
  have sum : (a+S b+1)/2 = S q := by dsimp only [S]; linarith [sp.value]
  let X := 2*(S v+1-S q)-D v n
  have x0 : 0 < X := by
    have d := dnext v n
    change S q < S v+1-D v (n+1) at hi
    dsimp only [X]; linarith
  have xH : X < D v n := by
    have p := gapOf_pos q
    change S v+1-D v n ≤ q at lo
    dsimp only [X,S] at lo ⊢
    linarith
  have ae' : a = Z v-D v (j-1) := by rw [ae, ← sjD, show j-1+1=j by omega]
  have be : S b = v+1+D v (j-1)-D v n-X := by
    dsimp only [X, S, Z] at ae' sum ⊢
    linarith
  have bl : S v+1-D v n-X < q := by dsimp only [X,S] at hi ⊢; linarith
  have rlim := upper_ref ih hv v1 hj jn x0 xH (be ▸ (succ_eq sp.right).1) bl
  have pl : edge v (S v) n < S q := iv.2.2.2.2.1.trans_lt (by dsimp only [S]; linarith [gapOf_pos q])
  have ref : partner v (S v) (S q) n = v+1-X := by rw [ref_eq]; dsimp only [X,S,Z]; ring
  have lim := (FusibleNumber.Theorem6.Interior.step hv (by linarith)
    (show FusibleNumber.Theorem6.edge v n < S q by rwa [edge_agree])
    (show S q < FusibleNumber.Theorem6.edge v (n+1) by rw [edge_agree]; exact piv.2.2.2.2.2)).inverse_limit
    (ref.symm ▸ rlim)
  exact lim.2.2 ⟨q,hq,rfl⟩

theorem conj_below_3_reduced (star : StrictStarLowRows)
    (mixed : MixedDigitsRows) (upper : DoubleUpperRows)
    {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q) (hlt : q < 3) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  conj_below_3_of_rows (fun q hq _ => earlierRun q hq) star mixed upper iv hq hlt

#print axioms earlierRun
#print axioms conj_below_3_reduced
end
end FusibleNumber.TheoremC.HeightBridge

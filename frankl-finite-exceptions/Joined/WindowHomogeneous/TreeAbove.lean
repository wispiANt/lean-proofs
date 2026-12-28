module

public import Joined.WindowHomogeneous.GroupChild
public import Joined.WindowHomogeneous.Halving
public import Joined.WindowMerge.FreeTreeMean

@[expose] public section

/-! 18.7 above the constant sizes. From children for all groups of `A` to `2A` rows with bounded
moments one gets a child for every balanced tree, with mean at least the sum of the means of the
leaves, minus `CτnA^{-2/5}` for 14.3 and `Cξ²` per merge for the errors. -/

open MeasureTheory WindowMerge WindowRepairs Window Window.Location Filter
open scoped BigOperators Topology
namespace WindowHomogeneous
noncomputable section

def leafSum (L : ℕ → ℝ) (t : MergeShape) : ℝ :=
  MergeShape.rec (motive := fun _ => ℝ) (fun e => L (e+1)) (fun _ _ x y => x+y) t

theorem leafSum_linear (c : ℝ) (t : MergeShape) : leafSum (fun n => c*n) t = c*t.rows := by
  induction t with
  | leaf e => rfl
  | split x y hx hy =>
    change leafSum (fun n => c*n) x+leafSum (fun n => c*n) y = c*((x.rows+y.rows:ℕ):ℝ)
    rw [hx,hy]; push_cast; ring

/-- All leaves have sizes in `S`. -/
def LeafOK (S : ℕ → Prop) (t : MergeShape) : Prop :=
  MergeShape.rec (motive := fun _ => Prop) (fun e => S (e+1)) (fun _ _ x y => x ∧ y) t

theorem leafSum_mono {L M : ℕ → ℝ} {S : ℕ → Prop} (h : ∀ n, S n → L n ≤ M n) (t : MergeShape)
    (ht : LeafOK S t) : leafSum L t ≤ leafSum M t := by
  induction t with
  | leaf e => exact h _ ht
  | split x y hx hy => exact add_le_add (hx ht.1) (hy ht.2)

theorem halving_leaves {A : ℕ} (hA : 1 ≤ A) {q : ℕ} (hq : 3 ≤ q) (n : ℕ)
    (hn : A ≤ n) (hadm : Admissible q n) : ∃ t : MergeShape, t.rows = n ∧ t.IsBalanced A ∧
      LeafOK (fun m => A ≤ m ∧ m < 2*A ∧ Admissible q m) t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n (2*A) with h | h
    · refine ⟨.leaf (n-1),?_,?_,?_⟩
      · change n-1+1 = n; omega
      · change A ≤ n-1+1; omega
      · change A ≤ n-1+1 ∧ n-1+1 < 2*A ∧ Admissible q (n-1+1)
        rw [Nat.sub_add_cancel (by omega)]; exact ⟨hn,h,hadm⟩
    · obtain ⟨ha,hb⟩ := hadm.halves hq (by omega)
      obtain ⟨x,hx,hx',hx₂⟩ := ih (upHalf n) (by unfold upHalf; omega) (by unfold upHalf; omega) ha
      obtain ⟨y,hy,hy',hy₂⟩ := ih (loHalf n) (by unfold loHalf; omega) (by unfold loHalf; omega) hb
      refine ⟨.split x y,?_,?_,hx₂,hy₂⟩
      · change x.rows+y.rows = n; rw [hx,hy,halves_add]
      · change x.rows ≤ y.rows+1 ∧ y.rows ≤ x.rows+1 ∧ _ ∧ _
        rw [hx,hy]
        exact ⟨(halves_near n).2,(halves_near n).1.trans (Nat.le_succ _),hx',hy'⟩

/-- Lower bound for the means, the recursion of 14.3. -/
def meanFloor (n : ℝ) : ℝ := 10*n*(1-n^(-2/5:ℝ))

theorem meanFloor_step {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hxy : x ≤ y+1) (hyx : y ≤ x+1) :
    meanFloor x+meanFloor y+(x+y)^(3/5:ℝ) ≤ meanFloor (x+y) := by
  -- the step of the budget in WindowMerge.FreeTreeMean, which is private there
  have hpow : (11/10:ℝ) ≤ (3/2:ℝ)^(2/5:ℝ) := by
    apply (Real.rpow_le_rpow_iff (by norm_num : (0:ℝ) ≤ 11/10)
      (by positivity : 0 ≤ (3/2:ℝ)^(2/5:ℝ)) (by norm_num : (0:ℝ) < 5)).mp
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3/2)]
    norm_num [show (2/5:ℝ)*5=2 by norm_num, Real.rpow_natCast]
  have hn : 0 < x+y := by linarith
  have hs (z : ℝ) (hz : 2 ≤ z) (hle : 3/2*z ≤ x+y) :
      z*(11/10*(x+y)^(-2/5:ℝ)) ≤ z*z^(-2/5:ℝ) := by
    have hz' : 0 < z := by linarith
    apply mul_le_mul_of_nonneg_left _ hz'.le
    refine (mul_le_mul_of_nonneg_right hpow (by positivity)).trans ?_
    rw [show (-2/5:ℝ) = -(2/5) by ring,Real.rpow_neg hn.le,Real.rpow_neg hz'.le,
      ← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity),
      ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3/2) hz'.le]
    exact Real.rpow_le_rpow (by positivity) hle (by norm_num)
  have he : (x+y)^(3/5:ℝ) = (x+y)*(x+y)^(-2/5:ℝ) := by
    rw [show (3/5:ℝ) = 1+(-2/5) by norm_num,Real.rpow_add hn,Real.rpow_one]
  unfold meanFloor
  rw [he]
  linarith only [hs x hx (by linarith),hs y hy (by linarith)]

theorem meanFloor_ge {x : ℝ} (hx : 4 ≤ x) : 1 ≤ meanFloor x := by
  have h : x^(-2/5:ℝ) ≤ 4/5 := by
    calc
      x^(-2/5:ℝ) ≤ 4^(-2/5:ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by norm_num)
      _ ≤ 4/5 := by
        rw [show (-2/5:ℝ) = -(2/5) by ring,Real.rpow_neg (by norm_num)]
        apply inv_le_of_inv_le₀ (by norm_num)
        rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0:ℝ) < 5),
          ← Real.rpow_mul (by norm_num)]
        norm_num [show (2/5:ℝ)*5=2 by norm_num,Real.rpow_natCast]
  unfold meanFloor; nlinarith

theorem meanFloor_le {x : ℝ} (hx : 0 ≤ x) : meanFloor x ≤ 10*x := by
  unfold meanFloor; nlinarith [mul_nonneg hx (Real.rpow_nonneg hx (-2/5))]

/-- A child for the group test with the quantities carried along the tree. -/
def TreeChild (s : HomogeneousSequence) (i : ℕ) (C₀ ε R h : ℝ) (q n : ℕ) (U m : ℝ) : Prop :=
  ∃ c : Child (s.N i) (s.d i) (s.coeff i) (groupTest s i C₀ ε q n) (winR R (s.tau i)) n,
    c.bottom ∧ (∀ z, |z| ≤ n*winR R (s.tau i) →
      c.pass z ≤ poolProb (s.d i) n (s.coeff i) z (groupTest s i C₀ ε q n)) ∧
    spread c.μ c.X h ≤ U ∧ ∫ x, c.X x ∂c.μ = m

theorem Child.mean_le {N d n : ℕ} {v : Fin N → ℝ} {P : Finset (Fin N) → Prop} {H : ℝ}
    (c : Child N d v P H n) : ∫ x, c.X x ∂c.μ ≤ c.hi := by
  have hi : Integrable c.X c.μ := Integrable.of_mem_Icc _ _ c.meas.aemeasurable c.mem
  calc
    _ ≤ ∫ _x, c.hi ∂c.μ := integral_mono_ae hi (integrable_const _) (c.mem.mono fun _ h => h.2)
    _ = _ := by simp

/-- The constant of 14.3. -/
def capConst (h : ℝ) : ℝ := 50*12800*(2+4/(h-2))^2+1

/-- `C` of the error in `node_error`. -/
def errConst : ℝ := 4+192*(24*13824^4)

set_option maxHeartbeats 1000000 in
/-- One merge for tree children. -/
theorem tree_step {s : HomogeneousSequence} {i : ℕ} {C₀ ε R h : ℝ} {q a b : ℕ}
    (hs : Good s i) (hN : 12 ≤ s.N i) (hd : 200 ≤ s.d i) (hC₀ : 9 ≤ C₀)
    (hR : 4*C₀ ≤ winR R (s.tau i))
    (w : ScoreWin (s.N i) (s.d i) (s.coeff i) (s.tau i) (winR R (s.tau i)))
    (hh : 2 < h) (hh' : h < 17/8) (hsc : ScaleOK h (s.tau i) (winR R (s.tau i)) (s.d i))
    (herr : ∀ (k : ℝ), 0 ≤ k → k ≤ 3 → ∀ P₁ P₂ : Row (s.N i) → Prop,
      ∀ (c₁ : Child (s.N i) (s.d i) (s.coeff i) P₁ (winR R (s.tau i)) a)
        (c₂ : Child (s.N i) (s.d i) (s.coeff i) P₂ (winR R (s.tau i)) b),
      c₁.bottom → c₂.bottom →
      (∀ t ∈ Set.Icc (-((a+b:ℕ)*winR R (s.tau i))) ((a+b:ℕ)*winR R (s.tau i)),
        0 ≤ nodeErr c₁ c₂ (badPool s i C₀ ε q (a+b)) t) ∧
      (∫ t in -((a+b:ℕ)*winR R (s.tau i))..((a+b:ℕ)*winR R (s.tau i)),
        (1+|t|)^k*nodeErr c₁ c₂ (badPool s i C₀ ε q (a+b)) t) ≤ errConst*(s.xi i)^2)
    (hξ : errConst*(s.xi i)^2 ≤ 1) (g : Geo (s.N i) (s.d i) a b)
    {X mx Y my : ℝ} (hx : TreeChild s i C₀ ε R h q a X mx) (hy : TreeChild s i C₀ ε R h q b Y my)
    (hlow : ∀ t : ℝ, mx+my-capConst h*s.tau i/(a+b:ℕ)*(X+Y)-errConst*(s.xi i)^2 ≤ t →
      -((a+b:ℕ)*winR R (s.tau i))/2 ≤ t) :
    ∃ t : ℝ, |t-mx-my| ≤ capConst h*s.tau i/(a+b:ℕ)*(X+Y) ∧ ∃ U m,
      TreeChild s i C₀ ε R h q (a+b) U m ∧ t-errConst*(s.xi i)^2 ≤ m ∧ |m-t| ≤ 1 ∧
      U ≤ (3/2)*(1+if (s.r i:ℝ) ≤ 10485760*(a+b:ℕ) then (64:ℝ) else 0)*(X+Y)+
        50000001*((a+b:ℕ):ℝ)^(8/5:ℝ) := by
  obtain ⟨c₁,b₁,-,u₁,rfl⟩ := hx
  obtain ⟨c₂,b₂,-,u₂,rfl⟩ := hy
  have hH₀ : 0 < winR R (s.tau i) := by linarith
  have hm₀ : 0 < a+b := by have := g.a_pos; omega
  have hE := herr h (by linarith) (by linarith) _ _ c₁ c₂ b₁ b₂
  have hE₀ := (herr 0 le_rfl (by norm_num) _ _ c₁ c₂ b₁ b₂).2
  simp only [Real.rpow_zero,one_mul] at hE₀
  obtain ⟨t,h₁,c,h₂,h₃,h₄,h₅⟩ := det_node g w hH₀ (r := s.r i) (h := h)
    (by simp only [HomogeneousSequence.N,Nat.cast_mul]) hh hh' hsc c₁ c₂ b₁.1 b₂.1
    (groupTest s i C₀ ε q (a+b)) (badPool s i C₀ ε q (a+b)) (groupTest_shift hs)
    (fun S T hST hS hT => group_merge hC₀ (by have := g.ab; have := g.b_pos; omega)
      (by have := g.ba; have := g.a_pos; omega) hST hS hT) (hE.2.trans hξ) hE.1
  have hcoef : 0 ≤ capConst h*s.tau i/(a+b:ℕ) := by
    have : 0 ≤ s.tau i := NNReal.coe_nonneg _
    unfold capConst; positivity
  have h₁' : |t-∫ x, c₁.X x ∂c₁.μ-∫ x, c₂.X x ∂c₂.μ| ≤ capConst h*s.tau i/(a+b:ℕ)*(X+Y) :=
    h₁.trans (mul_le_mul_of_nonneg_left (add_le_add u₁ u₂) hcoef)
  have h₂' : t-errConst*(s.xi i)^2 ≤ ∫ x, c.X x ∂c.μ := by linarith
  refine ⟨t,h₁',spread c.μ c.X h,∫ x, c.X x ∂c.μ,⟨c,⟨?_,?_⟩,?_,le_rfl,rfl⟩,h₂',h₃,h₅.trans ?_⟩
  · refine (hlow _ ?_).trans c.mean_le
    linarith [(abs_le.mp h₁').1]
  · rw [h₄]
    exact group_bottom hs hN w hm₀ g.size (by linarith) hR
  · intro z _
    exact (h₄ z).le
  · gcongr

/-- `K` of 14.3. -/
def spreadConst (base : ℝ) : ℝ := (65:ℝ)^25*(base+302*50000001)

theorem balanced_rows_ge {A : ℕ} {t : MergeShape} (h : t.IsBalanced A) : A ≤ t.rows := by
  induction t with
  | leaf e => exact h
  | split x y hx hy => exact (hx h.2.2.1).trans (Nat.le_add_right _ _)

set_option maxHeartbeats 1000000 in
/-- **18.7 above the constant sizes.** -/
theorem tree_above {ε : ℝ} (hε : 0 < ε) : ∃ A₀ : ℕ, ∃ C₁ : ℝ, 9 ≤ C₁ ∧ 4 ≤ A₀ ∧
    ∀ {C₀ R h base : ℝ} {A : ℕ}, C₁ ≤ C₀ → 1 ≤ R → 2 < h → h < 17/8 → 0 ≤ base → A₀ ≤ A →
    ∀ {s : HomogeneousSequence}, s.Valid ε →
    ∀ᶠ i in atTop, ∀ (q : ℕ) (L : ℕ → ℝ) (t : MergeShape) (S : ℕ → Prop), 8 ≤ ε*q → 8 ≤ q →
      q ≤ A → t.IsBalanced A → 5*t.rows ≤ 3*s.r i → LeafOK S t →
      (∀ n, S n → -1 ≤ L n ∧ ∃ U, TreeChild s i C₀ ε R h q n U (L n) ∧ U ≤ base*n) →
      ∃ U m, TreeChild s i C₀ ε R h q t.rows U m ∧
        leafSum L t-(20*capConst h*spreadConst base*(A:ℝ)^(-2/5:ℝ)*s.tau i+
          errConst*(s.xi i)^2)*t.rows ≤ m := by
  obtain ⟨A₁,C₁,hA₁,hC₁,hmain⟩ := node_error hε
  refine ⟨max 4 ⌈A₁⌉₊,C₁,hC₁,le_max_left _ _,?_⟩
  intro C₀ R h base A hC hR hh hh' hb hA s hs
  have hcap : 0 ≤ capConst h := by unfold capConst; positivity
  have hK : 0 ≤ spreadConst base := by unfold spreadConst; positivity
  have hA₂ : A₁ ≤ A := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hA)
  have hA₄ : 4 ≤ A := (le_max_left _ _).trans hA
  filter_upwards [hmain hC hR hs,eventually_scale (C := max 20 (4*C₀)) hs hR,
    eventually_scaleOK hs hR hh hh',hs.1.eventually_ge_atTop 41943040,
    hs.2.2.2.1.eventually_le_const (show 0 < 1/(4*capConst h*spreadConst base+1) by positivity),
    ((xi_tendsto hs).pow 2).eventually_le_const
      (show (0:ℝ)^2 < 1/(2*errConst) by unfold errConst; norm_num)] with i h₁ h₂ hsc hr hτs hξs
  obtain ⟨hg,hN,hd,hτ,-,-,-,hC₂,-,hw⟩ := h₂
  intro q L t S hq hq₁ hqA hbal hrows hleaf hchild
  set H := winR R (s.tau i) with hH
  have hH₂₀ : 20 ≤ H := (le_max_left _ _).trans hC₂
  have hHC : 4*C₀ ≤ H := (le_max_right _ _).trans hC₂
  have hec : (0:ℝ) < errConst := by unfold errConst; norm_num
  have hω : errConst*(s.xi i)^2 ≤ 1/2 := by
    rw [le_div_iff₀ (by positivity)] at hξs; linarith
  have hω₀ : 0 ≤ errConst*(s.xi i)^2 := by positivity
  have hτK : 2*capConst h*s.tau i*spreadConst base ≤ 1/2 := by
    rw [le_div_iff₀ (by positivity)] at hτs
    linarith
  let Valid (t : MergeShape) (U m bud : ℝ) : Prop := 0 ≤ U ∧ (LeafOK S t →
    TreeChild s i C₀ ε R h q t.rows U m ∧ -meanFloor t.rows ≤ m ∧
      leafSum L t-bud-errConst*(s.xi i)^2*(t.rows-1) ≤ m)
  have hspread {n : ℕ} {U m : ℝ} (hc : TreeChild s i C₀ ε R h q n U m) : 0 ≤ U := by
    obtain ⟨c,-,-,hu,-⟩ := hc
    refine le_trans ?_ hu
    unfold spread
    have : 0 ≤ ∫ x, (c.X x-∫ y, c.X y ∂c.μ)^2 ∂c.μ := integral_nonneg fun _ => sq_nonneg _
    positivity
  obtain ⟨U,m,bud,hv,-,hbud⟩ := free_canonical_tree_realization A (s.r i) t hA₄ hr hbal hrows
    base (capConst h) (s.tau i) hb hcap hτ.le Valid
    (fun e he _ => by
      by_cases hS : S (e+1)
      · obtain ⟨h₃,U,h₄,h₅⟩ := hchild _ hS
        refine ⟨U,L (e+1),⟨hspread h₄,fun _ => ⟨h₄,?_,?_⟩⟩,h₅⟩
        · have := meanFloor_ge (x := ((MergeShape.leaf e).rows:ℝ))
            (by exact_mod_cast (show 4 ≤ e+1 by omega))
          linarith
        · change L (e+1)-0-errConst*(s.xi i)^2*(((e+1:ℕ):ℝ)-1) ≤ L (e+1)
          have : 0 ≤ errConst*(s.xi i)^2*(((e+1:ℕ):ℝ)-1) :=
            mul_nonneg hω₀ (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) e])
          linarith
      · exact ⟨0,0,⟨le_rfl,fun h => absurd h hS⟩,by positivity⟩)
    (by
      intro x y t' n extra hbal' hrows' X mx bx Y my by' hvx hvy hX hY
      obtain ⟨hxy,hyx,hbx,hby⟩ := hbal'
      have hxA : A ≤ x.rows := (balanced_rows_ge hbx)
      have hyA : A ≤ y.rows := (balanced_rows_ge hby)
      have hnn : (0:ℝ) < x.rows+y.rows := by
        have : 0 < x.rows := by omega
        positivity
      have hnn' : (t'.rows:ℝ) = x.rows+y.rows := Nat.cast_add _ _
      by_cases hS : LeafOK S t'
      swap
      · refine ⟨mx+my,?_,0,mx+my,⟨le_rfl,fun h => absurd h hS⟩,by simp,?_⟩
        · rw [show mx+my-mx-my = 0 by ring,abs_zero]
          have := hvx.1; have := hvy.1; positivity
        · have := hvx.1; have := hvy.1
          have : 0 ≤ extra := by unfold extra; split_ifs <;> norm_num
          positivity
      obtain ⟨cx,fx,lx⟩ := hvx.2 hS.1
      obtain ⟨cy,fy,ly⟩ := hvy.2 hS.2
      have hrows₂ : 5*(x.rows+y.rows) ≤ 3*s.r i := hrows'
      have g : Geo (s.N i) (s.d i) x.rows y.rows := by
        refine ⟨hd,by omega,by omega,hxy,hyx,?_⟩
        have := Nat.mul_le_mul_right (s.d i) hrows₂
        have e : 3*s.r i*s.d i = 3*s.N i := by simp only [HomogeneousSequence.N]; ring
        rw [e,mul_assoc] at this
        exact this
      have hxA' : (A:ℝ) ≤ x.rows := by exact_mod_cast hxA
      have hyA' : (A:ℝ) ≤ y.rows := by exact_mod_cast hyA
      have hA' : (4:ℝ) ≤ A := by exact_mod_cast hA₄
      have hfl := meanFloor_step (x := x.rows) (y := y.rows) (by linarith) (by linarith)
        (by exact_mod_cast hxy) (by exact_mod_cast hyx)
      have hp : (1:ℝ) ≤ ((x.rows:ℝ)+y.rows)^(3/5:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hcost : capConst h*s.tau i/(x.rows+y.rows:ℕ)*(X+Y) ≤
          1/2*((x.rows:ℝ)+y.rows)^(3/5:ℝ) := by
        have k (z : ℝ) (hz : 0 ≤ z) (hle : z ≤ (x.rows:ℝ)+y.rows) :
            spreadConst base*z^(8/5:ℝ) ≤ spreadConst base*((x.rows:ℝ)+y.rows)^(8/5:ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz hle (by norm_num)) hK
        have k₁ : X ≤ _ := LE.le.trans hX (k _ (Nat.cast_nonneg _) (by linarith))
        have k₂ : Y ≤ _ := LE.le.trans hY (k _ (Nat.cast_nonneg _) (by linarith))
        have e : ((x.rows:ℝ)+y.rows)^(8/5:ℝ) = (x.rows+y.rows)*((x.rows:ℝ)+y.rows)^(3/5:ℝ) := by
          rw [show (8/5:ℝ) = 1+3/5 by norm_num,Real.rpow_add hnn,Real.rpow_one]
        rw [e] at k₁ k₂
        push_cast
        calc
          _ ≤ capConst h*s.tau i/((x.rows:ℝ)+y.rows)*(2*(spreadConst base*
              ((x.rows+y.rows)*((x.rows:ℝ)+y.rows)^(3/5:ℝ)))) := by
            gcongr; linarith
          _ = 2*capConst h*s.tau i*spreadConst base*((x.rows:ℝ)+y.rows)^(3/5:ℝ) := by
            field_simp
          _ ≤ _ := by gcongr
      have hflo : -meanFloor ((x.rows:ℝ)+y.rows) ≤ mx+my-
          capConst h*s.tau i/(x.rows+y.rows:ℕ)*(X+Y)-errConst*(s.xi i)^2 := by linarith
      obtain ⟨u,h₃,U,m,h₄,h₅,h₆,h₇⟩ := tree_step hg hN hd (hC₁.trans hC) hHC hw hh hh' hsc
        (q := q) (a := x.rows) (b := y.rows)
        (fun k hk hk' P₁ P₂ c₁ c₂ => h₁ k q _ _ hk hk' hq hq₁ (by omega)
          (hA₂.trans (by push_cast; linarith)) g P₁ P₂ c₁ c₂) (by linarith) g cx cy
        (fun u hu => by
          refine le_trans ?_ (hflo.trans hu)
          have := meanFloor_le hnn.le
          push_cast
          nlinarith)
      refine ⟨u,?_,U,m,⟨hspread h₄,fun _ => ⟨h₄,?_,?_⟩⟩,h₆,?_⟩
      · exact h₃
      · rw [hnn']
        linarith [(abs_le.mp h₃).1]
      · rw [hnn']
        change leafSum L x+leafSum L y-(bx+by'+|u-mx-my|)-_ ≤ m
        have := (abs_le.mp (le_refl |u-mx-my|)).1
        linarith
      · exact h₇)
  obtain ⟨-,hv⟩ := hv
  obtain ⟨h₃,-,h₄⟩ := hv hleaf
  refine ⟨U,m,h₃,le_trans ?_ h₄⟩
  have e : spreadConst base = (65:ℝ)^25*(base+302*50000001) := rfl
  rw [← e] at hbud
  linarith

end
end WindowHomogeneous

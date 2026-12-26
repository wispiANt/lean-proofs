module
public import KSDouble
public import KSUlocalMoment
public import KSUrect
@[expose] public section
namespace U
open KS KSWarning KSRandom KSLocal KSScalar KSAssembly KSAttachment Finset Filter Topology ULocal
noncomputable section
variable {c δ ε z : ℝ} {V : Type} [Fintype V] [DecidableEq V]

theorem sub_eq (hc : 0 < c) (he : c < Real.exp 1) : alpha c = beta c := by
  rcases (alpha_le_beta hc).eq_or_lt with h|h
  · exact h
  have dg (x : ℝ) : HasDerivAt (g c) (-c * g c x) x := by
    unfold g; simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (-c)).exp
  have df (x : ℝ) : HasDerivAt (fun u => g c (g c u) - u) (c^2*g c x*g c (g c x)-1) x := by
    convert ((dg (g c x)).comp x (dg x)).sub (hasDerivAt_id' x) using 1
    · rfl
    ring
  obtain ⟨x,_,hx⟩ := exists_hasDerivAt_eq_zero (f := fun u => g c (g c u) - u)
    h (continuous_iff_continuousAt.mpr (fun x => (df x).continuousAt)).continuousOn
    (by change g c (beta c) - alpha c = _; rw [g_beta hc]; simp [beta]) (fun x _ => df x)
  have a := Real.add_one_le_exp (c*g c x - 1)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at a
  have b := mul_lt_mul_of_pos_left he (mul_pos hc (g_pos c x))
  have e := sub_eq_zero.mp hx
  rw [show g c (g c x) = (Real.exp (c*g c x))⁻¹ by rw [g,neg_mul,Real.exp_neg],
    ← div_eq_mul_inv, div_eq_iff (Real.exp_pos _).ne'] at e
  nlinarith

theorem dstable (E : V → V → Prop) : Stable (rev E) (· ∈ D E) := by
  intro i v e hv
  obtain ⟨x,y,ne,ex,ey,h⟩ := (nbr_D_iff_compatible E i).mp (mem_nbr.mpr ⟨v,hv,e⟩)
  have a := mem_D.mpr ((survives_iff_compatible ex).mpr ⟨y,ne.symm,ey,h⟩)
  by_cases b : x = v
  · subst v
    obtain ⟨M,m,s,f⟩ := h
    exact ⟨y,ne.symm,ey,mem_D.mpr ((survives_iff_compatible ey).mpr
      ⟨x,ne,ex,M,m,s,fun a ha => (f a ha).symm⟩)⟩
  exact ⟨x,b,ex,a⟩

theorem dupper {E : V → V → Prop} (sym : rev E = E) (t : ℕ) :
    D E ⊆ active (root (2*t+1+1)) E := by
  have st := dstable E
  rw [sym] at st
  intro i hi
  apply mem_active.mpr
  rw [root,sym]
  intro j e m
  have a : E j i := by rw [← sym]; exact e
  exact blocks E _ st (t+1) j i a ((msg_signal E t j i).mpr m) hi

theorem drobust {E : V → V → Prop} (sym : rev E = E) (K t : ℕ) (W : Finset V) :
    ∃ T : Finset V, (good E K t).card ≤ T.card + W.card * volume K (2*t+1) ∧
      Disjoint T W ∧ Stable (outside E W W) (· ∈ T) := by
  classical
  let F := outside E W W
  have st := dstable F
  have sr : rev F = F := by
    funext i j
    have r : E j i = E i j := congrFun (congrFun sym i) j
    simp [rev,F,outside,r,and_comm]
  rw [sr] at st
  refine ⟨D F \ W,?_,sdiff_disjoint,?_⟩
  · have sub : good E K t \ spoiled E K (2*t+1) W ⊆ D F \ W := by
      intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      obtain ⟨f,h⟩ := mem_good.mp a
      have ok := avoid_spoiled b
      have cert := robust_cert W W h f ok
      refine mem_sdiff.mpr ⟨mem_D.mpr (full_exposed (t := t) ?_),ok i (near_refl _ _ _)⟩
      intro w ew
      obtain ⟨j,ne,e,m⟩ := cert w ew
      exact ⟨j,ne,e,KSExposure.transfer F F _ (fun _ _ e => e) (fun _ _ _ e => e) t j w m⟩
    have cnt := card_le_card sub
    have b := spoiled_le E K (2*t+1) W
    have d := card_sdiff_add_card (good E K t) (spoiled E K (2*t+1) W)
    have e := card_le_card (show good E K t ⊆ good E K t ∪ spoiled E K (2*t+1) W from subset_union_left)
    omega
  · intro i v ev hv
    obtain ⟨j,ne,e,h⟩ := st i v ev (mem_sdiff.mp hv).1
    exact ⟨j,ne,e,mem_sdiff.mpr ⟨h,e.2.2⟩⟩

theorem upper_tail (hc : 0 < c) (he : 0 < ε) (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop, mass (c/n) (fun s : Board n =>
      (beta c + ε)*n < ((D (U.net s)).card:ℝ)) ≤ z := by
  have cont : Continuous (g c) := by unfold g; fun_prop
  obtain ⟨t,ht⟩ := (((cont.tendsto (alpha c)).comp
    ((tendsto_seq hc).comp (tendsto_add_atTop_nat 1))).eventually
    (gt_mem_nhds (show g c (alpha c) < beta c + ε/2 from lt_add_of_pos_right _ (half_pos he)))).exists
  change g c (seq c (t+1)) < beta c + ε/2 at ht
  filter_upwards [KSApprox.eventually_valid c,
    ulaw_root hc.le (2*t+1+1) _ (mul_pos (half_pos he) hz)] with n hn hl
  have pos : (0:ℝ) < n := by exact_mod_cast hn.1
  refine tail_from_error hn.1 (by positivity) ((div_le_one pos).mpr hn.2)
    (half_pos he) _ _ (fun _ => abs_nonneg _) ?_ hl
  intro s h
  apply le_trans _ (le_abs_self _)
  rw [rate,rate_seq]
  have a : ((D (U.net s)).card:ℝ) ≤ count (liftTest (root (2*t+1+1))) s :=
    Nat.cast_le.mpr (card_le_card (dupper (rev_net s) t))
  linarith [mul_lt_mul_of_pos_left ht pos]

def Typical (c : ℝ) (P : Event) :=
  ∀ z > (0:ℝ), ∀ᶠ n : ℕ in atTop, mass (c/n) (fun s : Board n => ¬ P n (U.net s)) ≤ z

theorem Typical.both {P Q : Event} (hc : 0 ≤ c) (a : Typical c P) (b : Typical c Q) :
    Typical c (fun n E => P n E ∧ Q n E) := by
  intro z hz
  filter_upwards [valid hc,a _ (half_pos hz),b _ (half_pos hz)] with n hn ha hb
  refine le_trans (cover hn.2.1 hn.2.2.le (B := fun s => ¬ P n (U.net s))
    ({()} : Finset Unit) (fun _ s => ¬ Q n (U.net s)) ?_) ?_
  · intro s h
    by_cases g : P n (U.net s)
    · exact .inr ⟨(),by simp,fun t => h ⟨g,t⟩⟩
    exact .inl g
  rw [sum_singleton]
  linarith

theorem many_good (hc : 0 < c) (hd : 0 < δ) (hz : 0 < z) :
    ∃ K t : ℕ, ∀ᶠ n : ℕ in atTop, mass (c/n) (fun s : Board n =>
      ¬ Many c δ K t n (U.net s)) ≤ z := by
  obtain ⟨a,ha,t,ht⟩ := coarse_senders hc (sub_lt_self (alpha c) hd)
  obtain ⟨K,hK⟩ := (ULocal.good_tail hc.le t ha hz).exists
  refine ⟨K,t,?_⟩
  filter_upwards [valid hc.le,hK] with n hn h
  refine (mass_mono hn.2.1 hn.2.2.le ?_).trans h
  intro s bad
  exact lt_of_not_ge fun b => bad ((le_div_iff₀ hn.1).mp ((ht t le_rfl).trans b))

def Thin (c : ℝ) := ∀ ε > (0:ℝ), Typical c (fun n E => (D E).card ≤ (alpha c + ε)*n)
def Robust (c : ℝ) := ∀ δ > (0:ℝ), ∀ z > (0:ℝ), ∃ ε > (0:ℝ),
    ∀ᶠ n : ℕ in atTop, mass (c/n) (fun s : Board n => ¬ URect.robust c δ ε n (U.net s)) ≤ z

theorem sub_thin (hc : 0 < c) (he : c < Real.exp 1) : Thin c := by
  intro ε h z hz
  simp only [not_le,sub_eq hc he]
  exact upper_tail hc h hz

theorem sub_robust (hc : 0 < c) (he : c < Real.exp 1) : Robust c := by
  intro δ hd z hz
  obtain ⟨K,t,h⟩ := many_good hc (half_pos hd) hz
  let B := volume K (2*t+1)
  obtain ⟨ε,hε,small⟩ : ∃ ε : ℝ, 0 < ε ∧ 2*ε*B ≤ δ/2 := by
    refine ⟨δ/2/(2*B+1),by positivity,?_⟩
    have := div_mul_cancel₀ (δ/2) (show (2:ℝ)*B+1 ≠ 0 by positivity)
    linarith [show 0 < δ/2/(2*B+1) by positivity]
  refine ⟨ε,hε,?_⟩
  filter_upwards [valid hc.le,h] with n hn hh
  refine (mass_mono hn.2.1 hn.2.2.le ?_).trans hh
  intro s
  apply mt
  intro many W hw
  obtain ⟨T,a,d,st⟩ := drobust (rev_net s) K t W
  refine ⟨T,?_,d,st⟩
  have le : ((good (U.net s) K t).card:ℝ) ≤ T.card + (W.card:ℝ)*B := by exact_mod_cast a
  unfold Many at many
  rw [sub_eq hc he] at many
  linarith [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg B : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_right small hn.1.le]

theorem union {n : ℕ} (hp : 0 ≤ c/n) (hq : c/n ≤ 1) (X Y : Board n → Prop) :
    mass (c/n) (fun s => X s ∨ Y s) ≤ mass (c/n) X + mass (c/n) Y := by
  simpa using cover hp hq (A := fun s => X s ∨ Y s) (B := X)
    ({()} : Finset Unit) (fun _ => Y) (fun s h => h.imp_right fun g => ⟨(),by simp,g⟩)

open KSRect in
theorem small_or_exact (hc : 0 < c) (hne : c ≠ Real.exp 1) (rob : Robust c) (hz : 0 < z) :
    ∃ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, mass (c/n) (fun s : Board n =>
      ∃ S, Witness (U.net s) (core (U.net s)) S ∧
        Disjoint S (nbr (core (U.net s)) S) ∧ (S.card:ℝ) ≤ ε*n) ≤ z := by
  have hz' : 0 < z/3 := by positivity
  obtain ⟨δ,hd,rate⟩ := choose_delta hc hne
  obtain ⟨K,t,many⟩ := many_good hc hd hz'
  obtain ⟨a,ha,ar⟩ := rob δ hd _ hz'
  obtain ⟨b,hb⟩ := choose_eps c hd (4*volume K (2*t+1))
  let e := min a b
  have ep : 0 < e := lt_min ha hb.pos
  have eb : e ≤ b := min_le_right _ _
  have se : Small c δ e (4*volume K (2*t+1)) :=
    ⟨ep,(mul_le_mul_of_nonneg_left eb hc.le).trans hb.internal,
     (mul_le_mul_of_nonneg_left eb (by positivity)).trans hb.collisions,
     (mul_le_mul_of_nonneg_left eb (by positivity)).trans hb.slack⟩
  refine ⟨e,ep,?_⟩
  have r := (URect.rare_tendsto hc.le hd rate se).eventually (gt_mem_nhds hz')
  filter_upwards [valid hc.le,many,ar,r] with n hn hm hr hu
  let P := fun s : Board n => ¬Many c δ K t n (U.net s)
  let Q := fun s : Board n => ¬URect.robust c δ a n (U.net s)
  let R := fun s : Board n => URect.rare c δ e n K t (U.net s)
  have h : mass (c/n) (fun s => P s ∨ (Q s ∨ R s)) ≤ z := by
    apply (U.union hn.2.1 hn.2.2.le P _).trans
    have q := U.union hn.2.1 hn.2.2.le Q R
    change mass (c/n) P ≤ z/3 at hm
    change mass (c/n) Q ≤ z/3 at hr
    change mass (c/n) R < z/3 at hu
    linarith
  refine (mass_mono hn.2.1 hn.2.2.le ?_).trans h
  rintro s ⟨S,w,d,hk⟩
  by_cases m : P s
  · exact .inl m
  by_cases q : Q s
  · exact .inr (.inl q)
  have br := not_not.mp q
  refine .inr (.inr ⟨S,_,w.rect.size,hk,d,?_,not_not.mp m,_,_,(run _).1,(run _).2,w.rect,rfl⟩)
  intro W hw
  exact br W (hw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_left a b) (by norm_num)) hn.1.le))

theorem exact_of_bounds (hc : 0 < c) (hne : c ≠ Real.exp 1) (rob : Robust c) (thin : Thin c) :
    Typical c Exact := by
  classical
  intro z hz
  have hz' : 0 < z/4 := by positivity
  obtain ⟨ε,he,h⟩ := small_or_exact hc hne rob hz'
  obtain ⟨K,t,g⟩ := many_good hc (half_pos he) hz'
  filter_upwards [valid hc.le,h,g,thin _ (half_pos he) _ hz'] with n hn hs hg hu
  refine (mass_mono hn.2.1 hn.2.2.le (B := fun s =>
    (∃ S, Witness (U.net s) (core (U.net s)) S ∧
        Disjoint S (nbr (core (U.net s)) S) ∧ (S.card:ℝ) ≤ ε*n) ∨
    (¬Many c (ε/2) K t n (U.net s)) ∨
    (¬ ((D (U.net s)).card:ℝ) ≤ (alpha c + ε/2)*n)) ?_).trans ?_
  · intro s fail
    obtain ⟨S,w,_,d⟩ := KSDouble.failure_witness (sym s) fail
    by_cases a : Many c (ε/2) K t n (U.net s)
    · by_cases b : ((D (U.net s)).card:ℝ) ≤ (alpha c + ε/2)*n
      · refine .inl ⟨S,w,d,?_⟩
        have small : (S.card:ℝ) + (good (U.net s) K t).card ≤ (D (U.net s)).card := by
          exact_mod_cast (Nat.add_le_add_left (card_le_card (filter_subset _ _)) _).trans (w.small t)
        unfold Many at a
        linarith
      exact .inr (.inr b)
    exact .inr (.inl a)
  · refine (U.union hn.2.1 hn.2.2.le _ _).trans ?_
    exact (add_le_add hs ((U.union hn.2.1 hn.2.2.le _ _).trans (add_le_add hg hu))).trans (by linarith)

end
end U

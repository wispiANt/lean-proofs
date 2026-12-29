module
public import Critical.FiniteMax
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF CrossMany Real Finset
namespace Critical.Finite
variable {r n t : ℕ} {p c : Fin r → ℝ} {a : Fin r → ℕ} {U : Fin r → Family n}

theorem score_block (hp : Parameters p) (s : ∑ i, a i = n-t) :
    score p (block n a) = H p n (fun i => a i) := by
  apply prod_congr rfl
  intro i _
  rw [← mass_dual,block,dual_omissions]
  exact mass_ball (hp.omit i) ((single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    (s.le.trans (Nat.sub_le _ _)))

theorem integer_le (hp : Parameters p) (hn : t ≤ n) (s : ∑ i, a i = n-t) :
    H p n (fun i => a i) ≤ Mn p t n :=
  (score_block hp s).ge.trans (score_le_Mn hp (block_cross hn s))

theorem complete_caps (hr : 2 ≤ r) {x : Fin r → ℝ} (l : ∀ i, 0 ≤ x i)
    (s : ∑ i, x i ≤ ((n-t : ℕ) : ℝ)) :
    ∃ d ∈ simplex r n t, x ≤ d := by
  let j : Fin r := ⟨0,by omega⟩
  let d := fun i => x i + if i = j then ((n-t : ℕ) : ℝ) - ∑ m, x m else 0
  have e : ∑ i, d i = ((n-t : ℕ) : ℝ) := by simp [d,sum_add_distrib]
  have w : x ≤ d := by
    intro i; unfold d; split <;> linarith
  have h (i) := (l i).trans (w i)
  refine ⟨d,⟨⟨h,fun i => ?_⟩,e⟩,w⟩
  exact (single_le_sum (f := d) (fun j _ => h j) (mem_univ i)).trans
    (e.le.trans (Nat.cast_le.mpr (Nat.sub_le _ _)))

theorem dominate (hp : Parameters p) (ht : r ≤ t) (hn : t ≤ n) (h : Cross t U)
    (pos : 0 < score p U) :
    ∃ d ∈ simplex r n t, score p U ≤ H p n d ∧ (score p U = H p n d → Balls t (fun i => dual (U i))) := by
  let D := fun i => dual (U i)
  let V := fun i => down (D i)
  let q := fun i => 1-p i
  let x := fun i => rank n (q i) (μ (q i) (D i))
  let y := fun i => rank n (q i) (μ (q i) (V i))
  have hu : UnionBound (n-t) D := (cross_iff hn U).mp h
  have pU := (profile_of_cross hp ht hn h pos).interior
  have ne (i) : (D i).Nonempty := by
    by_contra g
    have e : μ (q i) (D i) = μ (p i) (U i) := mass_dual _ _
    rw [not_nonempty_iff_eq_empty.mp g] at e
    exact (pU i).1.ne (by simpa [μ] using e)
  have sub (i) : D i ⊆ V i := down_contains _
  have hv := rank_bound hp.rows ht hn q hp.omit hp.critical V
    (fun i => (ne i).mono (sub i)) hu.downward
  have low (i) : 0 ≤ y i := by
    obtain ⟨A,hA⟩ := ne i
    have s : ball univ 0 ⊆ V i := by
      intro X hx
      have e : X = ∅ := by simpa using hx
      exact down_closed _ _ (sub i hA) _ (by simp [e])
    have z := (rank_strict n (hp.omit i)).monotoneOn (mass_mem (hp.omit i) _)
      (mass_mem (hp.omit i) _) (mass_mono (hp.omit i) s)
    rw [mass_ball (hp.omit i) (Nat.zero_le _),Nat.cast_zero,rank_F (hp.omit i)
      ⟨by norm_num,Nat.cast_nonneg _⟩] at z
    exact z
  obtain ⟨d,hd,b⟩ := complete_caps (n := n) (t := t) hp.rows low hv.1
  have le (i) : x i ≤ d i := le_trans ((rank_strict n (hp.omit i)).monotoneOn
      (mass_mem (hp.omit i) _) (mass_mem (hp.omit i) _) (mass_mono (hp.omit i) (sub i))) (b i)
  have sx (i) : x i ∈ Set.Icc (-1:ℝ) n ∧ F n (q i) (x i) = μ (p i) (U i) := by
    have z := rank_spec n (hp.omit i) (mass_mem (hp.omit i) (D i))
    exact ⟨z.1,z.2.trans (mass_dual _ _)⟩
  have sd (i) : d i ∈ Set.Icc (-1:ℝ) n :=
    ⟨(sx i).1.1.trans (le i),(simple_mem hd i).2⟩
  have m (i) : μ (p i) (U i) ≤ F n (q i) (d i) :=
    (sx i).2.ge.trans ((F_strict n (hp.omit i)).monotoneOn (sx i).1 (sd i) (le i))
  refine ⟨d,hd,prod_le_prod₀ (fun i _ => (pU i).1.le) (fun i _ => m i),fun eq => ?_⟩
  have g : x = d := by
    by_contra e
    obtain ⟨j,hj⟩ := Function.ne_iff.mp e
    have u := congrArg log eq
    unfold score at u
    rw [logH hp hd,log_prod (fun i _ => (pU i).1.ne')] at u
    apply u.not_lt
    apply sum_lt_sum (fun i _ => log_le_log (pU i).1 (m i))
    exact ⟨j,mem_univ _,log_lt_log (pU j).1 ((sx j).2.ge.trans_lt
      (F_strict n (hp.omit j) (sx j).1 (sd j) ((le j).lt_of_ne hj)))⟩
  apply (rank_bound hp.rows ht hn q hp.omit hp.critical D ne hu).2.mp
  change ∑ i, x i = _
  rw [g]; exact hd.2

theorem Mn_pos (hp : Parameters p) (hn : t ≤ n) : 0 < Mn p t n := by
  obtain ⟨a,ha⟩ := caps_exist hp.rows n t
  exact (H_pos hp (caps_mem ha)).trans_le (integer_le hp hn ha)

theorem upper (hp : Parameters p) (ht : r ≤ t) (hn : t ≤ n)
    (m : IsMaxOn (H p n) (simplex r n t) c) : Mn p t n ≤ H p n c := by
  obtain ⟨U,h,e⟩ := Mn_realized hp t n
  obtain ⟨d,hd,l,_⟩ := dominate hp ht hn h (e.symm ▸ Mn_pos hp hn)
  exact e.ge.trans (l.trans (m hd))

theorem classify (hp : Parameters p) (ht : r ≤ t) (hn : t ≤ n)
    (hc : c ∈ simplex r n t) (m : IsMaxOn (H p n) (simplex r n t) c)
    (h : Cross t U) (e : score p U = H p n c) :
    ∃ a : Fin r → ℕ, (∑ i, a i) = n-t ∧ c = (fun i => ↑(a i)) ∧ U = block n a := by
  obtain ⟨d,hd,l,g⟩ := dominate hp ht hn h (e.symm ▸ H_pos hp hc)
  obtain ⟨a,s,b⟩ := g (le_antisymm l ((m hd).trans e.ge))
  have aU : U = block n a := by
    funext i
    have y := congrArg dual (show dual (U i) = ball univ (a i) from b i)
    rw [dual_dual,← dual_omissions,dual_dual] at y
    exact y
  refine ⟨a,s,unique hp hc (caps_mem s) m ?_,aU⟩
  rw [← score_block hp s,← aU,e]

theorem integer_max (hp : Parameters p) (hn : t ≤ n) :
    ∃ a : Fin r → ℕ, (∑ i, a i) = n-t ∧ H p n (fun i => a i) ≤ Mn p t n ∧
      ∀ b : Fin r → ℕ, (∑ i, b i) = n-t → H p n (fun i => b i) ≤ H p n (fun i => a i) := by
  let T := (Fintype.piFinset (fun _ : Fin r => range (n+1))).filter (fun a => ∑ i, a i = n-t)
  have mem (a : Fin r → ℕ) (s : ∑ i, a i = n-t) : a ∈ T := by
    apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le ?_),s⟩
    exact (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (s.le.trans (Nat.sub_le _ _))
  obtain ⟨a,ha⟩ := caps_exist hp.rows n t
  obtain ⟨b,h,m⟩ := exists_max_image T (fun d => H p n (fun i => d i)) ⟨a,mem a ha⟩
  have s := (mem_filter.mp h).2
  exact ⟨b,s,integer_le hp hn s,fun z e => m z (mem z e)⟩

theorem sandwich (hp : Parameters p) (ht : r ≤ t) (hn : t ≤ n) :
    (∃ a : Fin r → ℕ, (∑ i, a i) = n-t ∧ H p n (fun i => a i) ≤ Mn p t n ∧
      ∀ b : Fin r → ℕ, (∑ i, b i) = n-t → H p n (fun i => b i) ≤ H p n (fun i => a i)) ∧
    ∃ c ∈ simplex r n t, IsMaxOn (H p n) (simplex r n t) c ∧
      (∀ d ∈ simplex r n t, H p n d = H p n c → d = c) ∧
      Mn p t n ≤ H p n c ∧
      (Mn p t n = H p n c ↔ ∃ a : Fin r → ℕ, c = (fun i => ↑(a i))) ∧
      (Mn p t n = H p n c → ∀ U : Fin r → Family n, Cross t U → score p U = Mn p t n →
        ∃ a : Fin r → ℕ, (∑ i, a i) = n-t ∧ c = (fun i => ↑(a i)) ∧ U = block n a) := by
  obtain ⟨c,hc,m⟩ := maximum hp n t
  have u := upper hp ht hn m
  refine ⟨integer_max hp hn,c,hc,m,fun d hd e => (unique hp hc hd m e.ge).symm,u,⟨?_,?_⟩,
    fun e _ h g => classify hp ht hn hc m h (g.trans e)⟩
  · intro e
    obtain ⟨U,h,g⟩ := Mn_realized hp t n
    obtain ⟨a,_,f,_⟩ := classify hp ht hn hc m h (g.trans e)
    exact ⟨a,f⟩
  rintro ⟨a,rfl⟩
  have s : ∑ i, (a i : ℝ) = ((n-t : ℕ) : ℝ) := hc.2
  exact le_antisymm u (integer_le hp hn (by exact_mod_cast s : ∑ i, a i = n-t))

theorem equal_exact (hp : Parameters p) (ht : r ≤ t) (hn : t ≤ n)
    (he : ∀ i j, p i = p j) (h : r ∣ n-t) :
    Mn p t n = score p (block n (fun _ => (n-t)/r)) ∧
    ∀ U : Fin r → Family n, Cross t U → score p U = Mn p t n → U = block n (fun _ => (n-t)/r) := by
  obtain ⟨c,hc,m⟩ := maximum hp n t
  let a := fun _ : Fin r => (n-t)/r
  have s : ∑ i, a i = n-t := by simp [a,Nat.mul_div_cancel' h]
  have e : c = fun i => (a i : ℝ) := by
    funext i
    rw [equal_bias hp he hc m]
    exact (Nat.cast_div h (by exact_mod_cast (show r ≠ 0 by have := hp.rows; omega))).symm
  have z : Mn p t n = H p n c :=
    le_antisymm (upper hp ht hn m) (by rw [e]; exact integer_le hp hn s)
  refine ⟨z.trans (by rw [e]; exact (score_block hp s).symm),fun U u g => ?_⟩
  obtain ⟨b,_,d,rfl⟩ := classify hp ht hn hc m u (g.trans z)
  have v : b = a := funext fun i => Nat.cast_injective (R := ℝ) (congrFun (d.symm.trans e) i)
  rw [v]
end Critical.Finite

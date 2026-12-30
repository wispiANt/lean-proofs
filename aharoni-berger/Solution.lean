module
public import Rainbow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Rainbow
open Classical Finset Real
variable {X Y I : Type}

theorem square [Fintype X] [Fintype Y] (E : Board I X Y) (R : Finset I) (m : ℕ) (hn : 1 ≤ R.card)
    (hr : Rows E R m) (hm : (m : ℝ) > (R.card : ℝ) - 1 + 8 * Real.sqrt ((R.card : ℝ) - 1)) :
    Full E R := square_of_quadratic quadratic m hn hr hm

theorem asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {I X Y : Type} [Fintype X] [Fintype Y] (E : Board I X Y)
      (R : Finset I) (m : ℕ), N ≤ R.card → Rows E R m →
      (R.card : ℝ) + (Real.sqrt 2 + ε) * Real.sqrt R.card ≤ m → Full E R :=
  asymptotic_of_lower eventually_quadratic ε hε

theorem twoShores [Fintype X] [Fintype Y] (E : Board I X Y) (R : Finset I) (s h d k : ℕ)
    (hc : R.card = s + h) (hh : 2 ≤ h) (hd : 0 < d) (hr : Rows E R (s+d))
    (hs : Maximum E R s) (hk : Lower d k) : (h-2)*d + 2*k ≤ s := by
  clear hd
  obtain ⟨S,sub,P,hp,cs,A,⟨T,ht⟩,ha⟩ := component hs (by omega)
  obtain ⟨W,sw,st,free⟩ := split_class ha ht
  have tv := (ha T ht).1
  have vw : Valid E S W :=
    ⟨fun e he => tv.1 e (sw he),tv.2.1.mono sw,tv.2.2.1.mono sw,tv.2.2.2.mono sw⟩
  have hr' : Rows E S (P.card+d) := by rw [hp];exact fun i hi => hr i (sub hi)
  have first := one_shore (h:=0) (V:=W) hk (by omega) hr' st (T:=T)
    ⟨ht,sw⟩ (fun _ hu => hu.2)
  simp only [zero_mul,add_zero] at first
  let Q := W.image (fun e => e.2.2)
  let D := P \ W.image (fun e => e.2.1)
  let B := reserveRows R S W
  let F := other E P W
  have cq : Q.card = W.card := card_image_iff.mpr vw.2.2.2
  have xs : W.image (fun e => e.2.1) ⊆ P := (image_mono _ sw).trans (ha T ht).2.1.subset
  have cd : D.card = s - W.card := by
    unfold D
    rw [card_sdiff_of_subset xs,hp,card_image_iff.mpr vw.2.2.1]
  have cb : B.card = Q.card + (h-2) + 1 := by
    have ws : W.image Prod.fst ⊆ S := by
      intro i hi
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      exact (vw.1 _ he).1
    unfold B reserveRows
    rw [card_sdiff_of_subset (sdiff_subset.trans sub),card_sdiff_of_subset ws,
      card_image_iff.mpr vw.2.1]
    omega
  have fr : Rows F B (Q.card+d) := by
    have rows : Rows (trim (flipRows E) D) R (s+d-D.card) := by
      apply trim_rows (flip_rows hr)
      intro i hi
      exact card_le_card_of_injOn Prod.snd (fun _ hb => (mem_filter.mp hb).2)
        (((flip_rows hr) i hi).2.2.mono (fun _ hb => (mem_filter.mp hb).1))
    rw [show s+d-D.card = Q.card+d by omega] at rows
    exact fun i hi => rows i (mem_sdiff.mp hi).1
  let C := {U : Picks I Y X | Valid F B U ∧ U.image (fun e => e.2.1) = Q}
  have start : W.image revEdge ∈ C := by
    refine ⟨⟨?_,(flip_valid vw).2⟩,?_⟩
    · intro e he
      obtain ⟨a,ha',rfl⟩ := mem_image.mp he
      refine ⟨mem_sdiff.mpr ⟨sub (vw.1 a ha').1,fun h =>
        (mem_sdiff.mp h).2 (mem_image_of_mem Prod.fst ha')⟩, mem_filter.mpr
        ⟨mem_image_of_mem Prod.swap (vw.1 a ha').2,fun h =>
          (mem_sdiff.mp h).2 (mem_image_of_mem (fun e => e.2.1) ha')⟩⟩
    · rw [image_image]; rfl
  have stab : Stable F B Q C := by
    intro U hu
    obtain ⟨hv,eq⟩ := hu
    refine ⟨hv,eq,?_⟩
    intro i hi hn b hb hy
    have hx : b.1 ∈ Q := by
      by_contra miss
      obtain ⟨V,hv',avoid⟩ := free b.1 miss
      have ins := extend hv hi hb hn (by rw [eq];exact miss) hy
      exact no_escape hs sub hp (ha V hv'.1).1 (ha V hv'.1).2.1 hv'.2 avoid ins
        (by rw [image_insert,eq]) miss
    have step := replace_at hv hi hb hn (by rw [eq];exact hx) hy
    exact ⟨hx,step.1,step.2.trans eq⟩
  have second := one_shore (V:=∅) hk cb fr stab start (fun _ _ => empty_subset _)
  omega

theorem partialSize (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {I X Y : Type} [Fintype X] [Fintype Y] (E : Board I X Y)
      (R : Finset I), N ≤ R.card → Rows E R R.card →
      ∃ T, Valid E R T ∧ (R.card : ℝ) - (1 / Real.sqrt 2 + ε) * Real.sqrt R.card ≤
        (T.card : ℝ) := by
  let a := 1 / Real.sqrt 2 + ε
  have ha : 0 < a := by unfold a; positivity
  have hb : 1/2 < a^2 := by
    have hh : (1 / Real.sqrt 2)^2 = 1/2 := by rw [div_pow,one_pow,Real.sq_sqrt (by norm_num)]
    rw [← hh]
    exact pow_lt_pow_left₀ (by unfold a;linarith) (by positivity) (by decide)
  let c := 1/(4*a^2)
  have cp : 0 < c := by unfold c; positivity
  have cu : c < 1/2 := by
    unfold c
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨D,hD⟩ := eventually_quadratic c cp cu
  obtain ⟨M,hM⟩ := exists_nat_gt (1/(1-2*c))
  let K := D+M+2
  refine ⟨4*K^2,?_⟩
  intro I X Y _ _ E R hn hr
  obtain ⟨s,hs⟩ := maximum_exists E R
  obtain ⟨T,ht,ct⟩ := hs.1
  let h := R.card-s
  have le := size_le ht
  have eq : R.card = s+h := by unfold h;omega
  have eq' : (R.card:ℝ) = s+(h:ℝ) := by exact_mod_cast eq
  refine ⟨T,ht,?_⟩
  rw [ct]
  change (R.card : ℝ) - a * Real.sqrt R.card ≤ s
  have sq : (h:ℝ)^2 ≤ a^2 * R.card := by
    by_cases small : h ≤ K
    · have hn' : 4*(K:ℝ)^2 ≤ R.card := by exact_mod_cast hn
      have hm : (h:ℝ)^2 ≤ (K:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left small 2
      nlinarith [mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg (α:=ℝ) R.card)]
    have hh : 2 ≤ h := by unfold K at *;omega
    obtain ⟨k,hk,ck⟩ := hD h (by unfold K at *;omega)
    have rows : Rows E R (s+h) := by rw [← eq];exact hr
    have bound := twoShores E R s h h k eq hh (by omega) rows hs hk
    have bound' : ((h-2:ℕ):ℝ)*h + 2*(k:ℝ) ≤ s := by exact_mod_cast bound
    rw [Nat.cast_sub hh,Nat.cast_ofNat] at bound'
    have mh : (M:ℝ) ≤ h := by exact_mod_cast (show M ≤ h by unfold K at *;omega)
    have hm := (div_lt_iff₀ (by linarith : 0 < 1-2*c)).mp (hM.trans_le mh)
    have bc : 4*c*(h:ℝ)^2 ≤ R.card := by
      linarith [mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg (α:=ℝ) h)]
    unfold c at bc
    rw [show 4*(1/(4*a^2)) = 1/a^2 by field_simp,div_mul_eq_mul_div,one_mul,
      div_le_iff₀ (by positivity)] at bc
    rwa [mul_comm] at bc
  have sq' : (a * Real.sqrt R.card)^2 = a^2 * R.card := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have p : 0 ≤ a * Real.sqrt R.card := mul_nonneg ha.le (Real.sqrt_nonneg _)
  nlinarith

theorem boundedFull [Fintype X] [Fintype Y] (E : Board I X Y) (R : Finset I) (m : ℕ) (μ : ℝ)
    (hu : 1 ≤ μ) (hb : Bounded E R μ) (hr : Rows E R m)
    (hm : (R.card : ℝ) + 14000 * μ * Real.log (2 * R.card) ^ 3 ≤ (m : ℝ)) :
    Full E R := by
  apply bounded_square_log E R m μ hu hb hr
  apply le_trans _ hm
  apply add_le_add le_rfl
  unfold limitSize
  by_cases hz : R.card = 0
  · simp [hz]
  have h := log_lower (show 1 ≤ R.card by omega)
  have p : 0 < μ := by linarith
  linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ μ*log (2*R.card)^2 by positivity),
    show 0 ≤ μ*log (2*R.card)^2 by positivity]

theorem compactFull [Fintype X] [Fintype Y] (E : Board I X Y) (R : Finset I) (m : ℕ) (μ : ℝ)
    (hu : 1 ≤ μ) (hb : Bounded E R μ) (hr : Rows E R m) (hy : Fintype.card Y = m)
    (hm : (R.card : ℝ) + 1300 * μ * Real.log (2 * R.card) ^ 2 ≤ (m : ℝ)) :
    Full E R := by
  clear hy
  exact bounded_square_log E R m μ hu hb hr hm

end Rainbow

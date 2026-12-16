module

public import Dow.Arc

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! Projection of a short arc to its primitive integer model. -/

open Finset
open scoped Pointwise
namespace Dow

variable {L : ℕ}

private theorem ball_mono {D : Finset (ZMod L)} (h : 0 ∈ D) {m n : ℕ} (hm : m ≤ n) :
    m • D ⊆ n • D := by
  induction hm with
  | refl => exact Subset.rfl
  | step _ ih =>
    rw [succ_nsmul]
    exact fun x hx => mem_add.mpr ⟨x, ih hx, 0, h, add_zero _⟩

/-- While a difference ball is proper, two steps of growth add a
disjoint translate of the reflected set. -/
theorem quotient_growth [NeZero L] (R : Finset (ZMod L)) (h0 : 0 ∈ R)
    (hgen : ∀ x : ZMod L, ∃ j : ℕ, x ∈ j • (R-R)) (n : ℕ)
    (hn : (2*n) • (R-R) ≠ univ) :
    n * #R ≤ #((2*n) • (R-R)) := by
  let D := R-R
  have hd : 0 ∈ D := mem_sub.mpr ⟨0,h0,0,h0,sub_zero _⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ] at hn ⊢
    have hstep : ¬ ((2*n+1) • D + D ⊆ (2*n+1) • D) := by
      intro he
      apply hn
      apply eq_univ_of_forall
      intro x
      obtain ⟨j,hj⟩ := hgen x
      apply ball_mono hd (show 2*n+1 ≤ 2*n+2 by omega)
      suffices j • D ⊆ (2*n+1) • D from this hj
      clear hj
      induction j with
      | zero => exact ball_mono hd (Nat.zero_le _)
      | succ j h =>
        rw [succ_nsmul]
        intro z hz
        obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
        exact he (mem_add.mpr ⟨a,h ha,b,hb,rfl⟩)
    obtain ⟨x,hx,hout⟩ := not_subset.mp hstep
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
    let T := R.image (fun c => y + (a-c))
    have ht : #T = #R := card_image_of_injective _ (fun _ _ he =>
      sub_right_inj.mp (add_left_cancel he))
    have hdis : Disjoint ((2*n) • D) T := by
      apply disjoint_left.mpr
      intro w hw hw'
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hw'
      apply hout
      rw [succ_nsmul]
      exact mem_add.mpr ⟨_,hw,c-b,mem_sub.mpr ⟨c,hc,b,hb,rfl⟩,by abel⟩
    have hsub : (2*n) • D ∪ T ⊆ (2*n+2) • D := by
      apply union_subset (ball_mono hd (by omega))
      intro w hw
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hw
      rw [succ_nsmul]
      exact mem_add.mpr ⟨y,hy,a-c,mem_sub.mpr ⟨a,ha,c,hc,rfl⟩,rfl⟩
    have h := card_le_card hsub
    rw [card_union_of_disjoint hdis,ht] at h
    rw [Nat.succ_mul]
    apply le_trans _ h
    apply Nat.add_le_add_right
    apply ih
    intro he
    apply hn
    exact eq_univ_of_forall fun x => ball_mono hd (show 2*n ≤ 2*n+2 by omega)
      (by rw [he]; exact mem_univ x)

private theorem generate [NeZero L] (S : Finset ℕ) (hs : 0 ∈ S)
    (hprim : ∀ d : ℕ, 0 < d → (∀ i ∈ S, d ∣ i) → d = 1) :
    let R := S.image (fun i : ℕ => (i : ZMod L))
    ∀ x : ZMod L, ∃ j : ℕ, x ∈ j • (R-R) := by
  classical
  intro R
  let D := R-R
  let P : ZMod L → Prop := fun x => ∃ j : ℕ, x ∈ j • D
  have hz : P 0 := ⟨0, by simp⟩
  have hadd {x y} (hx : P x) (hy : P y) : P (x+y) := by
    obtain ⟨j,hj⟩ := hx
    obtain ⟨k,hk⟩ := hy
    exact ⟨j+k, by rw [add_nsmul]; exact mem_add.mpr ⟨_,hj,_,hk,rfl⟩⟩
  have hneg {x} (hx : P x) : P (-x) := by
    obtain ⟨j,hj⟩ := hx
    refine ⟨j, ?_⟩
    induction j generalizing x with
    | zero => simpa using hj
    | succ j ih =>
      rw [succ_nsmul] at hj ⊢
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hj
      obtain ⟨c,hc,e,he,rfl⟩ := mem_sub.mp hb
      exact mem_add.mpr ⟨_,ih ha,e-c,mem_sub.mpr ⟨e,he,c,hc,rfl⟩,by abel⟩
  have hd : ∃ d : ℕ, 0 < d ∧ P d :=
    ⟨L, Nat.pos_of_ne_zero (NeZero.ne _), by rw [ZMod.natCast_self]; exact hz⟩
  let d := Nat.find hd
  have hd' : 0 < d ∧ P d := Nat.find_spec hd
  have hdiv (i : ℕ) (hi : P i) : d ∣ i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi0 : i = 0
      · rw [hi0]; exact dvd_zero _
      have he : d ≤ i := Nat.find_min' hd ⟨by omega,hi⟩
      have hsub : P (↑(i-d : ℕ)) := by
        rw [Nat.cast_sub he,sub_eq_add_neg]
        exact hadd hi (hneg hd'.2)
      have ht := ih (i-d) (by omega) hsub
      simpa [Nat.sub_add_cancel he] using dvd_add ht (dvd_refl d)
  have h1 : d = 1 := by
    apply hprim d hd'.1
    intro i hi
    apply hdiv
    refine ⟨1, ?_⟩
    rw [one_nsmul]
    exact mem_sub.mpr ⟨_,mem_image.mpr ⟨i,hi,rfl⟩,_,mem_image.mpr ⟨0,hs,rfl⟩,by simp⟩
  have hone : P 1 := by simpa [h1] using hd'.2
  have hall (i : ℕ) : P i := by
    induction i with
    | zero => simpa using hz
    | succ i ih => rw [Nat.cast_succ]; exact hadd ih hone
  intro x
  simpa only [ZMod.natCast_zmod_val] using hall x.val

/-- Choosing the shortest model over all dilations both fixes its endpoints
and divides out the gcd. The projected differences then generate the quotient. -/
theorem project_arc_scaled {K p : ℕ} [Fact p.Prime] {V W : Finset (ZMod p)} {x t : ZMod p} {l : ℕ}
    (hv : 2 ≤ #V) (hw : W ⊆ V) (hc : 999*#V < 1000*#W)
    (hs : W ⊆ arc x t (l+1)) (hl : 1000*K*l ≤ p) (ht : t ≠ 0) (hk : 1 ≤ K) :
    ∃ (u : ZMod p) (L : ℕ) (S : Finset ℕ), u ≠ 0 ∧ 0 < L ∧ 1000*K*L ≤ p ∧
      0 ∈ S ∧ L ∈ S ∧ (∀ i ∈ S, i ≤ L) ∧ 999*#V < 1000*#S ∧
      (∀ i ∈ S, ∀ j ∈ S, (i:ZMod p)*u - (j:ZMod p)*u ∈ V - V) ∧
      (let R := S.image (fun i : ℕ => (i:ZMod L))
       ∀ z : ZMod L, ∃ j : ℕ, z ∈ j • (R-R)) := by
  classical
  have hp := Nat.mul_le_mul_right l (Nat.mul_le_mul_left 1000 hk)
  rw [mul_assoc] at hp
  have hp' : 1000*l ≤ p := by nlinarith only [hp,hl]
  have hex : ∃ m : ℕ, ∃ a u : ZMod p, u ≠ 0 ∧ W ⊆ arc a u (m+1) :=
    ⟨l,x,t,ht,hs⟩
  let m := Nat.find hex
  have hm : m ≤ l := Nat.find_min' hex ⟨x,t,ht,hs⟩
  have hms := (Nat.mul_le_mul_left (1000*K) hm).trans hl
  obtain ⟨a,u,hu,ha⟩ := Nat.find_spec hex
  change W ⊆ arc a u (m+1) at ha
  have hm' := (card_le_card ha).trans (card_arc_le _ _ _)
  have hm0 : 0 < m := by omega
  let S := (range (m+1)).filter fun i : ℕ => a+(i:ZMod p)*u ∈ W
  have ht' (w : ZMod p) (h : w ∈ W) : ∃ i ∈ S, a+(i:ZMod p)*u = w := by
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp (ha h)
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,h⟩,rfl⟩
  have h0 : 0 ∈ S := by
    by_contra hn
    apply Nat.find_min hex (show m-1 < m by omega)
    refine ⟨a+u,u,hu,?_⟩
    intro w h
    obtain ⟨i,hi,rfl⟩ := ht' w h
    have hi0 : i ≠ 0 := by rintro rfl; contradiction
    have hi' := mem_range.mp (mem_filter.mp hi).1
    exact mem_arc.mpr ⟨i-1, by omega, by rw [Nat.cast_sub (by omega : 1 ≤ i)]; push_cast; ring⟩
  have htop : m ∈ S := by
    by_contra hn
    apply Nat.find_min hex (show m-1 < m by omega)
    refine ⟨a,u,hu,?_⟩
    intro w h
    obtain ⟨i,hi,rfl⟩ := ht' w h
    have him : i ≠ m := fun he => hn (he ▸ hi)
    have hi' := mem_range.mp (mem_filter.mp hi).1
    exact mem_arc.mpr ⟨i, by omega,rfl⟩
  have hle : ∀ i ∈ S, i ≤ m := fun i hi => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
  have hcard : #W ≤ #S := (card_le_card (show W ⊆ S.image (fun i : ℕ => a+(i:ZMod p)*u)
    from fun w h => mem_image.mpr (ht' w h))).trans card_image_le
  refine ⟨u,m,S,hu,hm0,by omega,h0,htop,hle,by omega,?_,?_⟩
  · intro i hi j hj
    exact mem_sub.mpr ⟨_,hw (mem_filter.mp hi).2,_,hw (mem_filter.mp hj).2,by abel⟩
  · let : NeZero m := ⟨hm0.ne'⟩
    apply generate S h0
    intro d hd hdiv
    by_contra hn
    have hd' : 1 < d := by omega
    have hdm := Nat.le_of_dvd hm0 (hdiv m htop)
    have hd0 : (d : ZMod p) ≠ 0 := by
      intro he
      have hh := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt (by omega : d < p), ZMod.val_zero] at hh
      omega
    apply Nat.find_min hex (Nat.div_lt_self hm0 hd')
    refine ⟨a,(d : ZMod p)*u,mul_ne_zero hd0 hu,?_⟩
    intro w h
    obtain ⟨i,hi,rfl⟩ := ht' w h
    refine mem_arc.mpr ⟨i/d,Nat.lt_succ_of_le (Nat.div_le_div_right (hle i hi)),?_⟩
    rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel (hdiv i hi)]


theorem project_arc {p : ℕ} [Fact p.Prime] {V W : Finset (ZMod p)} {x t : ZMod p} {l : ℕ}
    (hv : 2 ≤ #V) (hw : W ⊆ V) (hc : 999*#V < 1000*#W)
    (hs : W ⊆ arc x t (l+1)) (hl : 1000*l ≤ p) (ht : t ≠ 0) :
    ∃ (u : ZMod p) (L : ℕ) (S : Finset ℕ), u ≠ 0 ∧ 0 < L ∧ 1000*L ≤ p ∧
      0 ∈ S ∧ L ∈ S ∧ (∀ i ∈ S, i ≤ L) ∧ 999*#V < 1000*#S ∧
      (∀ i ∈ S, ∀ j ∈ S, (i:ZMod p)*u - (j:ZMod p)*u ∈ V - V) ∧
      (let R := S.image (fun i : ℕ => (i:ZMod L))
       ∀ z : ZMod L, ∃ j : ℕ, z ∈ j • (R-R)) := by
  simpa using project_arc_scaled (K := 1) hv hw hc hs (by simpa) ht le_rfl

theorem correct_lift_scaled {p : ℕ} (n : ℕ) (H : Finset (ZMod p)) (t : ZMod p) (L w : ℕ)
    (h : loss H ((L:ZMod p)*t) ≤ w) (i : ℕ) (hi : i < L) (z : ℤ)
    (hz : (z:ZMod L) = (i:ZMod L)) (hl : z.natAbs ≤ n*L)
    (hc : loss H ((z:ZMod p)*t) ≤ n*w) : loss H ((i:ZMod p)*t) ≤ 2*n*w := by
  have he : (z:ZMod L) = ((i:ℤ):ZMod L) := by simpa
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp he)
  have hle : k.natAbs ≤ n := by
    by_contra! h'
    rcases (show k ≤ -↑n-1 ∨ ↑n+1 ≤ k by omega) with h1|h1
    · have := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg L)
      have hz' : z ≤ (↑(n*L) : ℤ) := by omega
      push_cast at hz'
      nlinarith [show (i : ℤ) < L by omega, Int.natCast_nonneg i]
    · have := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg L)
      have hz' : -(↑(n*L) : ℤ) ≤ z := by omega
      push_cast at hz'
      nlinarith [show (i : ℤ) < L by omega]
  have hn (n : ℕ) : loss H ((n:ZMod p)*((L:ZMod p)*t)) ≤ n*w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Nat.succ_mul]
      exact (loss_add H _ _).trans (Nat.add_le_add ih h)
  have hkn : loss H ((k:ZMod p)*((L:ZMod p)*t)) ≤ k.natAbs*w := by
    obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg k
    · simpa using hn n
    · simpa [loss_neg] using hn n
  have hh : (i:ZMod p)*t = (z:ZMod p)*t + (k:ZMod p)*((L:ZMod p)*t) := by
    have hh := congrArg (fun q : ℤ => (q:ZMod p)) hk
    simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul] at hh
    linear_combination t * hh
  rw [hh]
  apply (loss_add _ _ _).trans
  have := hkn.trans (Nat.mul_le_mul_right w hle)
  rw [mul_assoc]
  omega

theorem correct_lift {p : ℕ} (H : Finset (ZMod p)) (t : ZMod p) (L w : ℕ)
    (h : loss H ((L:ZMod p)*t) ≤ w) (i : ℕ) (hi : i < L) (z : ℤ)
    (hz : (z:ZMod L) = (i:ZMod L)) (hl : z.natAbs ≤ 64*L)
    (hc : loss H ((z:ZMod p)*t) ≤ 64*w) : loss H ((i:ZMod p)*t) ≤ 128*w := by
  exact correct_lift_scaled 64 H t L w h i hi z hz hl hc

end Dow

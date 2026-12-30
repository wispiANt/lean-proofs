module
public import Moments

@[expose] public section
noncomputable section
namespace Valtr
open Finset Sweep

/-- Choose a line after thinning. The conflict estimate applies to every permitted
choice, so mapping the chosen slots to geometric lines preserves cardinality. -/
lemma recover (w : Sweep) {η A B c : ℝ} {J Q : ℤ}
    (he : 0 < η) (heq : η = 1/(1024*w.H)) (hw : w.H = 64*(2*w.D+2))
    (ha : A = 4*w.H/η) (hb : B = w.H+w.D*A) (hn : 2*A ≤ w.n)
    (pj : 0 < J) (pq : 0 < Q)
    (hj : 2*A+4 < J) (hq : (2*B+4+4*w.D)/w.H < Q)
    (hc : c = 1/(4*C w.H w.D)/(J*Q:ℝ)) :
    ∃ F : Finset Line, family c w.n w.P F ∧ ∀ L ∈ F,
      ∃ p ∈ w.P, ∃ q ∈ w.P, p ≠ q ∧ L.onLine p ∧ L.onLine q ∧ η*w.t ≤ gap p q := by
  classical
  obtain ⟨G,sub,manyG,good⟩ := w.many he heq hw
  obtain ⟨S,sg,count,same⟩ := thin G pj pq
  let ok (s : Slot) (a b : ℝ) := Fits w.n w.D w.H A B s a b ∧
    ∃ p ∈ w.P, ∃ q ∈ w.P, p ≠ q ∧ (actual w.t w.x w.y a b).onLine p ∧
      (actual w.t w.x w.y a b).onLine q ∧ η*w.t ≤ gap p q
  have ex (s : Slot) : ∃ r : ℝ × ℝ, s ∈ S → ok s r.1 r.2 := by
    by_cases hs : s ∈ S
    · obtain ⟨a,b,h⟩ := w.witness he ha hb hn (sub (sg hs)) (good s (sg hs))
      exact ⟨(a,b),fun _ => h⟩
    · exact ⟨(0,0),fun h => (hs h).elim⟩
  let r := fun s => (ex s).choose
  let L := fun s => actual w.t w.x w.y (r s).1 (r s).2
  have pair (s) (hs : s ∈ S) (z) (hz : z ∈ S) (ne : s ≠ z) :
      L s ≠ L z ∧ apart w.n w.P (L s) (L z) :=
    separated w.hn w.Dp.le w.Hp hj hq w.bx ((ex s).choose_spec hs).1
      ((ex z).choose_spec hz).1 (same s hs z hz) ne
  refine ⟨S.image L,⟨?_,?_⟩,?_⟩
  · have inj : Set.InjOn L S := fun s hs z hz h =>
      by_contra fun ne => (pair s hs z hz ne).1 h
    rw [card_image_of_injOn inj,hc]
    apply le_trans _ count
    rw [show 1/(4*C w.H w.D)/(J*Q:ℝ) * (w.n:ℝ)^2 =
      (w.n:ℝ)^2 / (4*C w.H w.D) / (J*Q:ℝ) by ring]
    exact div_le_div_of_nonneg_right manyG (by positivity)
  · intro l hl m hm ne
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hl
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
    exact (pair s hs z hz (fun h => ne (congrArg L h))).2
  · intro l hl
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hl
    exact ((ex s).choose_spec hs).2

theorem long_witnesses (D : ℝ) (hD : 1 ≤ D) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n ≥ N, ∀ P : Finset Pt, dense D n P →
        ∃ F : Finset Line, family c n P F ∧ ∀ L ∈ F,
          ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ L.onLine p ∧ L.onLine q ∧
            η * Real.sqrt n ≤ gap p q := by
  let H := 64*(2*D+2)
  let η := 1/(1024*H)
  let A := 4*H/η
  let B := H+D*A
  have hh : 1 ≤ H := by unfold H; linarith
  have ph : 0 < H := by linarith
  have pd : 0 < D := by linarith
  have pe : 0 < η := by unfold η; positivity
  have pa : 0 < A := by unfold A; positivity
  have pb : 0 < B := by unfold B; positivity
  obtain ⟨J,hj⟩ := exists_int_gt (2*A+4)
  obtain ⟨Q,hq⟩ := exists_int_gt ((2*B+4+4*D)/H)
  have pj : 0 < J := by exact_mod_cast (show (0:ℝ) < J by linarith)
  have pq : 0 < Q := by exact_mod_cast (show (0:ℝ) < Q from lt_trans (by positivity) hq)
  obtain ⟨N,hN⟩ := exists_nat_gt (2+(2*H)^2+2*A)
  have nl : 2 ≤ N := by exact_mod_cast (show (2:ℝ) ≤ N by nlinarith)
  refine ⟨1/(4*C H D)/(J*Q:ℝ),η,by unfold C; positivity,pe,N,nl,?_⟩
  intro n hn P hd
  have nn : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast nl.trans hn
  have big : 2*H ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith)
  have na : 2*A ≤ n := by nlinarith
  obtain ⟨w,wn,wp,wd,wh⟩ := make_sweep hn' hd hD hh big
  rw [← wn,← wp]
  apply recover w (A := A) (B := B) pe _ _ _ _ _ pj pq hj
  all_goals simp only [wh,wd,wn]
  all_goals first | exact hq | exact na | rfl

theorem valtr (D : ℝ) (hD : 1 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n ≥ N, ∀ P : Finset Pt, dense D n P →
        ∃ F : Finset Line, family c n P F ∧ ∀ L ∈ F,
          ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ L.onLine p ∧ L.onLine q := by
  obtain ⟨c,η,hc,_,N,hN,h⟩ := long_witnesses D hD
  refine ⟨c,hc,N,hN,?_⟩
  intro n hn P hd
  obtain ⟨F,hF,g⟩ := h n hn P hd
  refine ⟨F,hF,?_⟩
  intro L hL
  obtain ⟨p,hp,q,hq,ne,a,b,_⟩ := g L hL
  exact ⟨p,hp,q,hq,ne,a,b⟩

end Valtr

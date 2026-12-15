module

public import Sumset.Lattice

@[expose] public section

open Finset
namespace Sumsets.Packing

variable {k h : ℕ} {x d u v w : Row k}

def short (h : ℕ) (u : Row k) : Prop :=
  0 < radius u ∧ radius u ≤ h ∧ ∑ i, u i = 0

lemma short_of_coeff (hd : d ∈ coeffVectors h k) : short h d := by
  obtain ⟨hd₀,hs,hw,_⟩ := mem_coeffVectors.mp hd
  refine ⟨rad_pos d hd₀,rad_le _ (by positivity) (fun i => ?_),hs⟩
  have := le_weight d i
  have := neg_le_weight hs i
  rw [abs_le]
  omega

structure Candidate (h : ℕ) (x d u v : Row k) : Prop where
  left : short h u
  right : short h v
  leftZero : dot u x = 0
  rightZero : dot v x = 0
  pos : 0 < area u v
  gen : ∃ m n : ℤ, ∀ i, d i = m*u i + n*v i

lemma Candidate.swap (H : Candidate h x d u v) : Candidate h x d v u := by
  refine ⟨H.right,H.left,H.rightZero,H.leftZero,by rw [area_swap]; exact H.pos,?_⟩
  obtain ⟨m,n,e⟩ := H.gen
  exact ⟨n,m,fun i => by rw [e,add_comm]⟩

structure Best (h : ℕ) (x d u v : Row k)  : Prop extends Candidate h x d u v where
  minimal : ∀ a b, Candidate h x d a b → radius u + radius v ≤ radius a + radius b
  tie : ∀ a b, Candidate h x d a b → radius u + radius v = radius a + radius b →
    area u v ≤ area a b

lemma Best.swap (H : Best h x d u v) : Best h x d v u := by
  refine ⟨H.toCandidate.swap, ?_, ?_⟩
  · intro a b hab
    rw [add_comm (radius v)]
    exact H.minimal _ _ hab
  · intro a b hab he
    rw [area_swap]
    exact H.tie _ _ hab ((add_comm _ _).trans he)

lemma choose_best (H : Candidate h x d u v) : ∃ a b, Best h x d a b ∧ radius a ≤ radius b := by
  let P (p : Row k × Row k) := Candidate h x d p.1 p.2
  let L (p : Row k × Row k) := radius p.1 + radius p.2
  obtain ⟨p,hp,m⟩ := minimize P L ⟨(u,v),H⟩
    (fun _ _ => add_nonneg (rad_nonneg _) (rad_nonneg _))
  obtain ⟨⟨a,b⟩,⟨hab,el⟩,t⟩ :=
    minimize (fun r => P r ∧ L r = L p) (fun r => area r.1 r.2)
      ⟨p,hp,rfl⟩ (fun _ hr => hr.1.pos.le)
  have B : Best h x d a b := by
    refine ⟨hab,fun c e he => el.le.trans (m (c,e) he),?_⟩
    intro c e he heq
    exact t (c,e) ⟨he, heq.symm.trans el⟩
  rcases le_total (radius a) (radius b) with h|h
  · exact ⟨a,b,B,h⟩
  · exact ⟨b,a,B.swap,h⟩

lemma replace_area {g b : ℤ} (hg : 0 < g) (E : ∀ i, v i = g*w i + b*u i)
    (hp : 0 < area u v) : area u v = g * area u w := by
  have he (p) : |minor u v p| = g * |minor u w p| := by
    rw [show minor u v p = g * minor u w p by
      unfold minor; rw [E,E]; ring, abs_mul, abs_of_pos hg]
  obtain ⟨p,hep⟩ := pivot _ hp
  rw [he] at hep
  have hw : 0 < area u w := by
    apply lt_of_lt_of_le _ (coord _ p)
    exact pos_of_mul_pos_right (hep.symm ▸ hp : 0 < g * |minor u w p|) hg.le
  obtain ⟨r,her⟩ := pivot _ hw
  apply le_antisymm
  · exact hep.ge.trans (mul_le_mul_of_nonneg_left (coord _ p) hg.le)
  · have h := coord (minor u v) r
    rw [he,her] at h
    exact h

lemma Best.replace (H : Best h x d u v) {g b : ℤ} (hg : 0 < g)
    (E : ∀ i, v i = g*w i + b*u i) (hw : radius w ≤ radius v) :
    radius v ≤ radius w ∧ g = 1 := by
  have he := replace_area hg E H.pos
  have hpos : 0 < area u w := pos_of_mul_pos_right (he ▸ H.pos : 0 < g * area u w) hg.le
  have sw : ∑ i, w i = 0 := by
    have hv := H.right.2.2
    simp_rw [E] at hv
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, H.left.2.2, mul_zero, add_zero] at hv
    exact (mul_eq_zero.mp hv).resolve_left hg.ne'
  have zw : dot w x = 0 := by
    have e : dot v x = g * dot w x + b * dot u x := by
      unfold dot
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [E]
      ring
    rw [H.rightZero,H.leftZero,mul_zero,add_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hg.ne'
  have hW : Candidate h x d u w := by
    refine ⟨H.left,⟨area_left (by rw [area_swap]; exact hpos : 0 < area w u),
      hw.trans H.right.2.1,sw⟩,H.leftZero,zw,hpos,?_⟩
    obtain ⟨m,n,hmn⟩ := H.gen
    exact ⟨m+n*b,n*g,fun i => by rw [hmn,E]; ring⟩
  have h₁ := H.minimal _ _ hW
  have h₂ := H.tie _ _ hW (by omega)
  refine ⟨by omega,?_⟩
  by_contra hn
  have := mul_lt_mul_of_pos_right (show 1 < g by omega) hpos
  linarith

lemma best_area (H : Best h x d u v) (huv : radius u ≤ radius v) :
    radius u * radius v ≤ 2 * area u v := by
  have hu := H.left.1
  obtain ⟨i,hi⟩ := pivot u hu
  obtain ⟨b,hb⟩ := center (v i) (u i) (by rwa [hi])
  let w : Row k := fun j => v j - b*u j
  have hv : radius v ≤ radius w := by
    rcases le_total (radius v) (radius w) with h|h
    · exact h
    exact (H.replace (by decide : (0:ℤ) < 1)
      (b := b) (w := w) (fun j => by dsimp [w]; ring) h).1
  obtain ⟨j,hj⟩ := pivot w (hu.trans_le (huv.trans hv))
  have he : u i * w j = minor u v (i,j) + u j * w i := by
    simp only [minor,w]
    ring
  have hh := abs_add_le (minor u v (i,j)) (u j * w i)
  rw [← he,abs_mul,abs_mul,hi,hj] at hh
  rw [hi] at hb
  have hj' := mul_le_mul_of_nonneg_right (coord u j) (abs_nonneg (w i))
  have hb' := mul_le_mul_of_nonneg_left (show 2*|w i| ≤ radius u from hb) hu.le
  have hp : |minor u v (i,j)| ≤ area u v := coord _ _
  linarith [mul_le_mul_of_nonneg_left hv hu.le, mul_le_mul_of_nonneg_left huv hu.le]

lemma Best.lift (H : Best h x d u v) : ∃ z, dot v z = 1 := by
  obtain ⟨z,hg,hd⟩ := bezout v H.right.1
  let g := dot v z
  let w : Row k := fun i => v i / g
  have E (i) : v i = g*w i + 0*u i := by
    rw [zero_mul,add_zero]
    exact (Int.mul_ediv_cancel' (hd i)).symm
  have hw : radius w ≤ radius v := by
    apply rad_le _ (rad_nonneg _)
    intro i
    have hc := coord v i
    rw [E, zero_mul,add_zero,abs_mul,abs_of_pos (show 0 < g from hg)] at hc
    have := mul_le_mul_of_nonneg_right (show 1 ≤ g from hg) (abs_nonneg (w i))
    linarith
  exact ⟨z,(H.replace hg E hw).2⟩

def Onto (u v : Row k) : Prop := ∀ a b : ℤ, ∃ z, dot u z = a ∧ dot v z = b

lemma best_onto (H : Best h x d u v) (huv : radius u ≤ radius v) : Onto u v := by
  obtain ⟨z,hz⟩ := H.swap.lift
  let b := dot v z
  let r : Row k := v - b • u
  have hr : r ≠ 0 := by
    intro e
    have h : minor u v = 0 := by
      have hv := sub_eq_zero.mp e
      funext p
      rw [hv]
      simp only [minor,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      ring
    have h₀ := H.pos
    unfold area at h₀
    rw [h] at h₀
    exact h₀.not_ge (rad_le _ le_rfl (by simp))
  obtain ⟨y,hg,hd⟩ := bezout r (rad_pos r hr)
  let g := dot r y
  have hg1 : g = 1 := by
    by_contra hn
    have hg2 : 2 ≤ g := by change 0 < g at hg; omega
    obtain ⟨m,hm⟩ := center_pos b g hg
    let c := b - m*g
    let w : Row k := fun i => r i / g + m*u i
    have E (i) : v i = g*w i + c*u i := by
      have hh : g*(r i/g) = v i - b*u i := Int.mul_ediv_cancel' (hd i)
      dsimp only [w,c]
      rw [mul_add,hh]; ring
    have hw : radius w ≤ radius v := by
      apply rad_le _ (rad_nonneg _)
      intro i
      apply le_of_mul_le_mul_left _ (show 0 < g from hg)
      have he : g*w i = v i - c*u i := by rw [E i]; ring
      have hh := abs_sub (v i) (c*u i)
      rw [← he,abs_mul,abs_mul,abs_of_pos (show 0 < g from hg)] at hh
      have hb := mul_le_mul_of_nonneg_right (show 2*|c| ≤ g from hm) (rad_nonneg v)
      linarith [coord v i, mul_le_mul_of_nonneg_left ((coord u i).trans huv) (abs_nonneg c),
        mul_le_mul_of_nonneg_right hg2 (rad_nonneg v)]
    exact hn (H.replace hg E hw).2
  let t := y - dot u y • z
  have ht : dot u t = 0 := by rw [dot_elim,hz,mul_one,sub_self]
  have hv : dot v t = 1 := by
    rw [dot_elim,mul_comm]
    change dot (v - b • u) y = 1 at hg1
    simp only [dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,
      sum_sub_distrib,mul_assoc,← mul_sum] at hg1
    exact hg1
  intro a e
  refine ⟨(0 - (-a) • z) - (a*b-e) • t,?_,?_⟩
  · rw [dot_elim,dot_elim,ht,hz]
    simp [dot]
  · rw [dot_elim,dot_elim,hv]
    change dot v 0 - -a*b - (a*b-e)*1 = e
    rw [show dot v 0 = 0 by simp [dot]]
    ring

end Sumsets.Packing

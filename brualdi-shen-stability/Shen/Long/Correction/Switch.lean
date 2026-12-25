module

public import Shen.Long.Correction.Pairing
public import Shen.Long.Reserves.Loss
public import Shen.Anchors

@[expose] public section

namespace BrualdiShen.Correction
open Finset Long Long.Reserves
variable {k n : ℕ} {A : Board (2*k) n} (G : Groups A)

def refSide (i : Fin (2*k)) : Bool := decide (A i G.ref = A G.x G.ref)

theorem balanced_ref (hA : Balanced A) : ∑ i, sign (refSide G i) = 0 := by
  have he (i) : sign (refSide G i) = A G.x G.ref * A i G.ref := by
    rcases hA.signs i G.ref with a|a <;> rcases hA.signs G.x G.ref with b|b <;>
      simp [refSide,sign,a,b]
  simp only [he,← mul_sum,hA.cols,mul_zero]

abbrev targets := crossings A G.x G.y G.ref

theorem side_x : refSide G G.x = true := by simp [refSide]
theorem side_y : refSide G G.y = false := by
  simp [refSide,Ne.symm (mem_filter.mp G.mem).2]

variable {G} {p : Fin (2*k) × Fin (2*k)}

theorem target_info (hp : p ∈ targets G) :
    p.1 ≠ G.x ∧ p.2 ≠ G.y ∧ refSide G p.1 = true ∧ refSide G p.2 = false := by
  obtain ⟨a,b⟩ := mem_product.mp hp
  obtain ⟨ha,ia⟩ := mem_erase.mp a
  obtain ⟨hb,jb⟩ := mem_erase.mp b
  refine ⟨ha,hb,by simp [refSide,(mem_filter.mp ia).2],?_⟩
  simp [refSide,(mem_filter.mp jb).2,Ne.symm (mem_filter.mp G.mem).2]

theorem mem_targets (hA : Balanced A) {i j} (hi : refSide G i = true)
    (hj : refSide G j = false) (hx : i ≠ G.x) (hy : j ≠ G.y) : (i,j) ∈ targets G := by
  simp [refSide] at hi hj
  have h := (mem_filter.mp G.mem).2
  have he : A j G.ref = A G.y G.ref := by
    rcases hA.signs j G.ref with a|a <;> rcases hA.signs G.x G.ref with b|b <;>
      rcases hA.signs G.y G.ref with c|c <;> omega
  simp [targets,crossings,side,hx,hy,hi,he]

/-- Relabel the two tails in exactly the selected columns. As they
have equal signs, conjugation preserves opposite pairing. -/
theorem relabel (P : Matching A) (i x : Fin (2*k)) (T : Finset (Fin n))
    (h : ∀ v ∈ T, A i v = A x v) :
    ∃ Q : Matching A, (∀ v ∉ T, Q.mate v = P.mate v) ∧
      ∀ v ∈ T, ∀ a b, Q.weight a b v = P.weight (Equiv.swap i x a) (Equiv.swap i x b) v := by
  let σ := fun v => if v ∈ T then Equiv.swap i x else Equiv.refl _
  have inv (v a) : σ v (σ v a) = a := by unfold σ; split <;> simp
  have pres (v a) : A (σ v a) v = A a v := by
    by_cases hv : v ∈ T
    · by_cases ha : a = i
      · subst a; simp [σ,hv,h v hv]
      by_cases hb : a = x
      · subst a; simp [σ,hv,h v hv]
      simp [σ,hv,Equiv.swap_apply_of_ne_of_ne ha hb]
    · simp [σ,hv]
  let Q : Matching A := {
    mate := fun v a => σ v (P.mate v (σ v a))
    inv := by intro v a; simp only [inv]; rw [P.inv v, inv]
    flip := by intro v a; rw [pres,P.flip,pres] }
  refine ⟨Q, fun v hv => by funext a; simp [Q,σ,hv], ?_⟩
  intro v hv a b
  have he : Q.mate v a = b ↔ P.mate v (σ v a) = σ v b := by
    rw [← (σ v).injective.eq_iff]
    change σ v (σ v _) = _ ↔ _
    rw [inv]
  have he' : σ v = Equiv.swap i x := by simp [σ,hv]
  rw [← he']
  simp only [Matching.weight,he,pres]

/-- A switch on this occurrence adds d at the chosen nonanchor pair. -/
structure Ready (G : Groups A) (p : Fin (2*k) × Fin (2*k)) (P : Matching A)
    (v : Fin n) (d : ℤ) : Prop where
  equal : A p.1 v = A G.x v
  first : P.mate v p.1 = p.2 ∨ P.mate v p.1 = G.y
  second : P.mate v G.x = p.2 ∨ P.mate v G.x = G.y
  change : P.weight G.x p.2 v = P.weight p.1 p.2 v + d

theorem switch_set (hp : p ∈ targets G) (P : Matching A) (T : Finset (Fin n)) (d : ℤ)
    (h : ∀ v ∈ T, Ready G p P v d) :
    ∃ Q : Matching A, (∀ v ∉ T, Q.mate v = P.mate v) ∧
      (∀ i j, refSide G i = refSide G j → Q.skew i j = P.skew i j) ∧
      (∀ q ∈ targets G, q ≠ p → Q.skew q.1 q.2 = P.skew q.1 q.2) ∧
      Q.skew p.1 p.2 = P.skew p.1 p.2 + T.card * d := by
  obtain ⟨hx,hy,hi,hj⟩ := target_info hp
  obtain ⟨Q,keep,sw⟩ := relabel P p.1 G.x T (fun v hv => (h v hv).equal)
  have outside (v) (hv : v ∉ T) (i j) : Q.weight i j v = P.weight i j v := by
    rw [Matching.weight,Matching.weight,keep v hv]
  have vanish (v) (hv : v ∈ T) (a b) (ha : a = p.1 ∨ a = G.x)
      (hb : b ≠ p.2) (hb' : b ≠ G.y) : P.weight a b v = 0 := by
    have hm : P.mate v a = p.2 ∨ P.mate v a = G.y := by
      rcases ha with rfl|rfl
      · exact (h v hv).first
      · exact (h v hv).second
    rcases hm with hm|hm <;> simp [Matching.weight,hm,Ne.symm hb,Ne.symm hb']
  refine ⟨Q, keep, ?_, ?_, ?_⟩
  · intro i j he
    apply sum_congr rfl
    intro v _
    by_cases hv : v ∈ T
    · rw [sw v hv]
      have aux (a b) (ha : refSide G a = true) (hb : refSide G b = true)
          (ha' : a = p.1 ∨ a = G.x) : P.weight a b v = 0 := by
        apply vanish v hv a b ha'
        · rintro rfl; simp [hj] at hb
        · rintro rfl; simp [side_y] at hb
      have fixed (a) (ha : refSide G a = false) : Equiv.swap p.1 G.x a = a := by
        apply Equiv.swap_apply_of_ne_of_ne
        · rintro rfl; simp [hi] at ha
        · rintro rfl; simp [side_x] at ha
      have swtrue (a) (ha : refSide G a = true) : refSide G (Equiv.swap p.1 G.x a) = true := by
        by_cases e : a = p.1
        · subst a; simp [side_x]
        by_cases f : a = G.x
        · subst a; simp [hi]
        rwa [Equiv.swap_apply_of_ne_of_ne e f]
      have row (a b) (ha : refSide G a = true) (hb : refSide G b = true) :
          P.weight (Equiv.swap p.1 G.x a) b v = P.weight a b v := by
        by_cases e : a = p.1
        · subst a
          rw [Equiv.swap_apply_left,aux _ _ (side_x G) hb (.inr rfl),aux _ _ hi hb (.inl rfl)]
        by_cases f : a = G.x
        · subst a
          rw [Equiv.swap_apply_right,aux _ _ hi hb (.inl rfl),aux _ _ (side_x G) hb (.inr rfl)]
        rw [Equiv.swap_apply_of_ne_of_ne e f]
      cases a : refSide G i
      · rw [fixed i a,fixed j (he.symm.trans a)]
      · have b := he.symm.trans a
        rw [row _ _ a (swtrue _ b),P.antisymm _ i, row _ _ b a, P.antisymm i j v,neg_neg]
    · exact outside v hv i j
  · intro q hq hn
    obtain ⟨qx,qy,_,qj⟩ := target_info hq
    apply sum_congr rfl
    intro v _
    by_cases hv : v ∈ T
    · have a : q.2 ≠ p.1 := by intro e; rw [e,hi] at qj; contradiction
      have b : q.2 ≠ G.x := by intro e; rw [e,side_x] at qj; contradiction
      rw [sw v hv,Equiv.swap_apply_of_ne_of_ne a b]
      by_cases e : q.1 = p.1
      · have f : q.2 ≠ p.2 := fun k => hn (Prod.ext e k)
        rw [e,Equiv.swap_apply_left,vanish v hv _ _ (.inr rfl) f qy,
          vanish v hv _ _ (.inl rfl) f qy]
      rw [Equiv.swap_apply_of_ne_of_ne e qx]
    · exact outside v hv _ _
  · have a : p.2 ≠ p.1 := by intro e; rw [e,hi] at hj; contradiction
    have b : p.2 ≠ G.x := by intro e; rw [e,side_x] at hj; contradiction
    have hc : (T.card : ℤ) * d = ∑ v, if v ∈ T then d else 0 := by
      rw [← sum_filter]; simp
    rw [Matching.skew,Matching.skew,hc,← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases hv : v ∈ T
    · rw [sw v hv,Equiv.swap_apply_of_ne_of_ne a b,Equiv.swap_apply_left,
        ite_eq_left hv,(h v hv).change]
    · simp [outside v hv,hv]

/-- Every target receives its own set of signed unit switches. -/
theorem clear (P : Matching A) (L : Finset (Fin (2*k) × Fin (2*k))) (hl : L ⊆ targets G)
    (hr : ∀ p ∈ L, ∃ T ⊆ G.group p, ∃ d : ℤ, (∀ v ∈ T, Ready G p P v d) ∧
      P.skew p.1 p.2 + T.card * d = 0) :
    ∃ Q : Matching A,
      (∀ i j, refSide G i = refSide G j → Q.skew i j = P.skew i j) ∧
      (∀ p ∈ L, Q.skew p.1 p.2 = 0) ∧
      (∀ p ∈ targets G, p ∉ L → Q.skew p.1 p.2 = P.skew p.1 p.2 ∧
        ∀ v ∈ G.group p, Q.mate v = P.mate v) := by
  induction L using Finset.induction_on with
  | empty => exact ⟨P,by simp,by simp,by simp⟩
  | @insert p L h ih =>
    have hp := hl (mem_insert_self p L)
    have sub := subset_insert p L
    obtain ⟨R,hi,hz,hu⟩ := ih (sub.trans hl) (fun q hq => hr q (sub hq))
    obtain ⟨T,ht,d,hd,he⟩ := hr p (mem_insert_self p L)
    obtain ⟨hs,hm⟩ := hu p hp h
    have ready (v) (hv : v ∈ T) : Ready G p R v d := by
      have a := hd v hv
      have b := hm v (ht hv)
      refine ⟨a.equal, by rw [b]; exact a.first, by rw [b]; exact a.second, ?_⟩
      simp only [Matching.weight,b]
      exact a.change
    obtain ⟨Q,hq,hqi,hqu,hqp⟩ := switch_set hp R T d ready
    refine ⟨Q,fun i j e => (hqi i j e).trans (hi i j e),?_,?_⟩
    · intro q hq'
      rcases mem_insert.mp hq' with rfl|hq'
      · rw [hqp,hs,he]
      · rw [hqu q (hl (sub hq')) (fun e => h (e ▸ hq')),hz q hq']
    · intro q hq' hn
      have ne : q ≠ p := fun eq => hn (mem_insert.mpr (.inl eq))
      obtain ⟨a,b⟩ := hu q hq' (fun h' => hn (sub h'))
      refine ⟨(hqu q hq' ne).trans a, fun v hv => (hq v ?_).trans (b v hv)⟩
      exact fun h' => disjoint_left.mp (G.disjoint q hq' p hp ne) hv (ht h')

theorem finish (hA : Balanced A) (P : Matching A)
    (hi : ∀ i j, refSide G i = refSide G j → P.skew i j = 0)
    (hr : ∀ p ∈ targets G, ∃ T ⊆ G.group p, ∃ d : ℤ, (∀ v ∈ T, Ready G p P v d) ∧
      P.skew p.1 p.2 + T.card * d = 0) : Tiles A := by
  obtain ⟨Q,hq,hz,_⟩ := clear P _ (Subset.refl _) hr
  apply Q.tiles hA
  apply Q.double_star hA G.x G.y
  intro i hx hy
  cases a : refSide G i
  · refine ⟨G.x,fun j hj => ?_⟩
    cases b : refSide G j
    · exact (hq i j (a.trans b.symm)).trans (hi i j (a.trans b.symm))
    · rw [Q.skew_antisymm]
      have z : Q.skew j i = 0 := hz (j,i) (mem_targets hA b a hj hy)
      rw [z,neg_zero]
  · refine ⟨G.y,fun j hj => ?_⟩
    cases b : refSide G j
    · exact hz (i,j) (mem_targets hA a b hx hj)
    · exact (hq i j (a.trans b.symm)).trans (hi i j (a.trans b.symm))

end BrualdiShen.Correction

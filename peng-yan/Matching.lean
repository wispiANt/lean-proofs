module

public import Bridge
public import Optimize
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

public section

/-! Balanced bipartite graphs with both parts indexed by Fin n.
A x lists the neighbours of x. Only values of C on edges are used.
The recurrence uses properness at right vertices alone. -/
namespace Bipartite
open Finset
variable {n D t : ℕ} {α : Type*} [DecidableEq α]
variable (A : Fin n → Finset (Fin n)) (C : Fin n → Fin n → α)

@[expose] def Valid (S : Finset (Fin n)) (P : Equiv.Perm (Fin n)) := ∀ x ∈ S, P x ∈ A x
@[expose] def colors (S : Finset (Fin n)) (P : Equiv.Perm (Fin n)) := S.image fun x => C x (P x)

variable (hd : n ≤ 2*D) (hl : ∀ x, D ≤ #(A x))
  (hr : ∀ y, D ≤ #(univ.filter fun x => y ∈ A x))

include hd hl hr in
lemma complete (S : Finset (Fin n)) (P : Equiv.Perm (Fin n)) (hp : Valid A S P) :
    ∃ Q : Equiv.Perm (Fin n), Valid A univ Q ∧ #(colors C S P) ≤ #(colors C univ Q) + (n - #S) := by
  by_cases h : S = univ
  · subst S
    exact ⟨P,hp,by omega⟩
  obtain ⟨x,_,hx⟩ := Set.not_subset.mp (show ¬(↑(univ : Finset (Fin n)) : Set (Fin n)) ⊆ ↑S from
    fun hh => h (Finset.Subset.antisymm (subset_univ _) hh))
  change x ∉ S at hx
  have step : ∃ R : Equiv.Perm (Fin n), Valid A (insert x S) R ∧
      #(colors C S P) ≤ #(colors C (insert x S) R) + 1 := by
    by_cases hx' : P x ∈ A x
    · refine ⟨P, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact hx'
        exact hp i hi
      · exact (card_le_card (image_mono _ (subset_insert x S))).trans (Nat.le_succ _)
    obtain ⟨z,hz,hzx,hxz⟩ := PengYanBridge.matchingWitness P x
      (univ.filter fun i => P x ∈ A i) (A x) (by simp [hx']) hx'
      (by rw [Fintype.card_fin]; have := hr (P x); omega)
      (by rw [Fintype.card_fin]; have := hl x; omega)
    let R := (Equiv.swap x z).trans P
    have eq : ∀ i ∈ S, i ≠ z → R i = P i := fun i hi hne => by
      simp [R,Equiv.swap_apply_of_ne_of_ne (show i ≠ x by grind) hne]
    refine ⟨R,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa [R] using hxz
      by_cases e : i = z
      · subst i
        simpa [R] using (mem_filter.mp hzx).2
      rw [eq i hi e]
      exact hp i hi
    · apply le_trans _ (card_insert_le (C z (P z)) (colors C (insert x S) R))
      apply card_le_card
      intro c hc
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      by_cases e : i = z
      · subst i; exact mem_insert_self ..
      exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_insert_of_mem hi,by simp [eq i hi e]⟩)
  obtain ⟨R,hR,hc⟩ := step
  have hcard := card_insert_of_notMem hx
  have hle := card_le_univ (insert x S)
  rw [Fintype.card_fin] at hle
  obtain ⟨Q,hQ,hq⟩ := complete (insert x S) R hR
  exact ⟨Q,hQ,by omega⟩
termination_by n - #S
decreasing_by simp only [Fintype.card_fin] at *; omega

/-- At stage i, every unblocked colour can be omitted by an optimum
which leaves blocked rows and the unused partners from i onwards fixed. -/
def Ready (S : Finset (Fin n)) (P : Equiv.Perm (Fin n)) (t i : ℕ) (B : Finset α) :=
  B ⊆ colors C S P ∧
  (∀ x ∈ S, C x (P x) ∉ B → ∀ y ∈ S, C y (P y) = C x (P x) → y = x) ∧
  ∀ c, c ∉ B → ∃ Q : Equiv.Perm (Fin n), Valid A S Q ∧
    #(colors C S Q) = #(colors C S P) ∧ c ∉ colors C S Q ∧
    (∀ j : Fin n, i ≤ j.val → j.val < t → Q j = P j) ∧
    ∀ x ∈ S, C x (P x) ∈ B → Q x = P x

variable {A C} {S : Finset (Fin n)} {P : Equiv.Perm (Fin n)}
  (hmax : ∀ Q, Valid A S Q → #(colors C S Q) ≤ #(colors C S P))
  (hS : ∀ j : Fin n, j ∈ S ↔ t ≤ j.val)
  {B : Finset α} {i : Fin n} (hi : i.val < t) (r : Ready A C S P t i.val B)

-- Swap a reached row with the next unused row. If the old colour survives,
-- the missing colour raises the optimum, so the old colour must be unique.
include hmax hS hi r in
lemma exchange {x : Fin n} (hx : x ∈ S) (he : P i ∈ A x)
    (hc : C x (P i) ∉ B) (hb : C x (P x) ∈ B) :
    (∀ y ∈ S, C y (P y) = C x (P x) → y = x) ∧
    ∃ R : Equiv.Perm (Fin n), Valid A S R ∧ #(colors C S R) = #(colors C S P) ∧
      C x (P x) ∉ colors C S R ∧
      (∀ j : Fin n, i.val + 1 ≤ j.val → j.val < t → R j = P j) ∧
      ∀ y ∈ S, y ≠ x → C y (P y) ∈ B → R y = P y := by
  obtain ⟨Q,hQ,hm,hmiss,hfree,hfix⟩ := r.2.2 _ hc
  let R := (Equiv.swap x i).trans Q
  have hx' : R x = P i := by simp [R,hfree i le_rfl hi]
  have hxi := (hS x).mp hx
  have rest : ∀ y ∈ S, y ≠ x → R y = Q y := by
    intro y hy hyx
    have := (hS y).mp hy
    simp [R, Equiv.swap_apply_of_ne_of_ne hyx (show y ≠ i by grind)]
  have hv : Valid A S R := by
    intro y hy
    by_cases e : y = x
    · subst y; rwa [hx']
    rw [rest y hy e]; exact hQ y hy
  have sub : insert (C x (P i)) (colors C S Q) ⊆ insert (C x (P x)) (colors C S R) := by
    intro c h
    rcases mem_insert.mp h with rfl | h
    · exact mem_insert_of_mem (mem_image.mpr ⟨x,hx,by simp [hx']⟩)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    by_cases e : y = x
    · subst y; rw [hfix x hx hb]; exact mem_insert_self ..
    exact mem_insert_of_mem (mem_image.mpr ⟨y,hy,by simp [rest y hy e]⟩)
  have h := card_le_card sub
  rw [card_insert_of_notMem hmiss,hm] at h
  have hm' := hmax R hv
  have hn : C x (P x) ∉ colors C S R := by
    intro hmem
    rw [insert_eq_of_mem hmem] at h
    omega
  rw [card_insert_of_notMem hn] at h
  refine ⟨?_,R,hv,by omega,hn,?_,fun y hy e hby => (rest y hy e).trans (hfix y hy hby)⟩
  · intro y hy eq
    by_contra e
    apply hn
    exact mem_image.mpr ⟨y,hy,by rw [rest y hy e,hfix y hy (eq.symm ▸ hb),eq]⟩
  · intro j hj hj'
    have ej : j ≠ x := by grind
    have ei : j ≠ i := by grind
    simp [R, Equiv.swap_apply_of_ne_of_ne ej ei,hfree j (by omega) hj']

variable (proper : ∀ y x z, y ∈ A x → y ∈ A z → C x y = C z y → x = z)

-- Unblock the colours at all reached rows simultaneously. Injectivity on these
-- rows gives the step inequality without assuming that every colour is new.
include hmax hS hi r proper hr in
lemma advance (size : #(univ \ S) = t) :
    ∃ B', Ready A C S P t (i.val+1) B' ∧ D + #B' ≤ #(colors C S P) + t + #B := by
  let N := univ.filter fun x => P i ∈ A x
  let Y := N.filter fun x => C x (P i) ∈ B
  let X := (N \ Y) ∩ S
  let f := fun x => C x (P x)
  let B' := B \ X.image f
  have info : ∀ x ∈ X, x ∈ S ∧ P i ∈ A x ∧ C x (P i) ∉ B := by
    simp [X,N,Y]; grind
  have unique : ∀ x ∈ X, ∀ y ∈ S, f y = f x → y = x := by
    intro x hx
    obtain ⟨a,b,c⟩ := info x hx
    by_cases e : f x ∈ B
    · exact (exchange hmax hS hi r a b c e).1
    exact r.2.1 x a e
  have sub : B' ⊆ B := sdiff_subset
  have sub' := sub.trans r.1
  refine ⟨B',⟨sub',?_,?_⟩,?_⟩
  · intro x hx h
    by_cases e : f x ∈ B
    · have hmem : f x ∈ X.image f := by
        by_contra hne; exact h (mem_sdiff.mpr ⟨e,hne⟩)
      obtain ⟨z,hz,eq⟩ := mem_image.mp hmem
      rw [unique z hz x hx eq.symm]
      exact unique z hz
    exact r.2.1 x hx e
  · intro c hc
    by_cases e : c ∈ B
    · have hmem : c ∈ X.image f := by
        by_contra hne; exact hc (mem_sdiff.mpr ⟨e,hne⟩)
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hmem
      obtain ⟨a,b,d⟩ := info x hx
      obtain ⟨R,hR,hm,hn,hf,hb⟩ := (exchange hmax hS hi r a b d e).2
      refine ⟨R,hR,hm,hn,hf,?_⟩
      intro y hy hby
      apply hb y hy _ (sub hby)
      rintro rfl
      exact (mem_sdiff.mp hby).2 (mem_image_of_mem f hx)
    obtain ⟨Q,hQ,hm,hn,hf,hb⟩ := r.2.2 c e
    exact ⟨Q,hQ,hm,hn,fun j hj => hf j (by omega),fun y hy hby => hb y hy (sub hby)⟩
  · have hY : #Y ≤ #B := by
      apply card_le_card_of_injOn (fun x => C x (P i))
      · exact fun _ h => (mem_filter.mp h).2
      intro x hx z hz
      exact proper _ _ _ (mem_filter.mp (mem_filter.mp hx).1).2
        (mem_filter.mp (mem_filter.mp hz).1).2
    have hX : #X ≤ #(colors C S P \ B') := by
      apply card_le_card_of_injOn f
      · intro x hx
        exact mem_sdiff.mpr ⟨mem_image_of_mem f (info x hx).1,
          fun h => (mem_sdiff.mp h).2 (mem_image_of_mem f hx)⟩
      exact fun x hx y hy eq => unique y hy x (info x hx).1 eq
    rw [card_sdiff_of_subset sub'] at hX
    have hle := card_le_card sub'
    have hn : N ⊆ X ∪ Y ∪ (univ \ S) := by
      intro x hx
      simp only [X,mem_union,mem_inter,mem_sdiff,mem_univ]
      tauto
    have h1 := (card_le_card hn).trans (card_union_le _ _)
    have h2 := card_union_le X Y
    have h3 : D ≤ #N := hr _
    omega

include hd hl hr proper in
theorem matchingBound (ht : t ≤ n) :
    ∃ Q : Equiv.Perm (Fin n), Valid A univ Q ∧
      t*D ≤ (t+1)* #(colors C univ Q) + 2*t^2 + t := by
  let S := univ.filter fun j : Fin n => t ≤ j.val
  have hs : ∀ j : Fin n, j ∈ S ↔ t ≤ j.val := by simp [S]
  have size : #(univ \ S) = t := by
    rw [← card_fin t]
    refine card_bij' (fun j h => ⟨j.val,by simp [S] at h; exact h⟩)
      (fun j _ => j.castLE ht) (by simp) (by simp [S]) (by simp) (by simp)
  obtain ⟨Q,hQ,_⟩ := complete A C hd hl hr ∅ (Equiv.refl _) (by simp [Valid])
  let T : Set ℕ := {k | ∃ P, Valid A S P ∧ #(colors C S P) = k}
  have hne : T.Nonempty := ⟨_,Q,fun j _ => hQ j (mem_univ _),rfl⟩
  have hb : BddAbove T := ⟨#S,by rintro _ ⟨P,_,rfl⟩; exact card_image_le⟩
  obtain ⟨P,hp,eq⟩ := Nat.sSup_mem hne hb
  have opt : ∀ R, Valid A S R → #(colors C S R) ≤ #(colors C S P) := by
    intro R hR
    rw [eq]
    exact le_csSup hb ⟨R,hR,rfl⟩
  let m := #(colors C S P)
  have aux : ∀ j ≤ t, ∃ B, Ready A C S P t j B ∧ j*D + #B ≤ j*(m+t)+m := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨colors C S P,⟨Subset.rfl,?_,?_⟩,by simp [m]⟩
      · intro x hx h
        exact (h (mem_image_of_mem _ hx)).elim
      · exact fun c hc => ⟨P,hp,rfl,hc,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨B,hB,hj'⟩ := ih (by omega)
      obtain ⟨B',hB',step⟩ := advance hr opt hs (i := ⟨j,by omega⟩) hj hB proper size
      refine ⟨B',hB',?_⟩
      rw [Nat.succ_mul,Nat.succ_mul]
      dsimp [m] at *
      omega
  obtain ⟨B,_,hh⟩ := aux t le_rfl
  obtain ⟨R,hR,hc⟩ := complete A C hd hl hr S P hp
  rw [card_sdiff_of_subset (subset_univ S),card_fin] at size
  rw [size] at hc
  refine ⟨R,hR,?_⟩
  dsimp [m] at hh
  nlinarith [Nat.mul_le_mul_left t hc]


end Bipartite

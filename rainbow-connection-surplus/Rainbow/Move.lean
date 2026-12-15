module

public import Rainbow.Radius

@[expose] public section
open Finset
namespace Rainbow
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (C : ℕ → Finset (X V)) (i : ℕ)

def Aligned (f : X V → Bool) := ∀ x ∈ C i, ∀ y ∈ C i,
    d G x y ≤ 3*K i^5 → f x = f y

def inside (r : ℕ) (x : X V) := ∃ c ∈ C i, d G x c ≤ r

open Classical in
def move (r : ℕ) (x : X V) : X V :=
  if h : inside G C i r x then Classical.choose h else x

omit [DecidableEq V] in
lemma moved {r x} (h : inside G C i r x) :
    move G C i r x ∈ C i ∧ d G x (move G C i r x) ≤ r := by
  rw [move,dif_pos h]
  exact Classical.choose_spec h

omit [DecidableEq V] in
lemma still {r x} (h : ¬inside G C i r x) : move G C i r x = x := by rw [move,dif_neg h]

omit [DecidableEq V] in
lemma short (r x) : d G x (move G C i r x) ≤ r := by
  by_cases h : inside G C i r x
  · exact (moved G C i h).2
  · rw [still G C i h,d_self]; omega

lemma update (hc : Centres G i (C i)) {f} (hp : Protected G C (i+1) f)
    (ha : Aligned G C i f) {r} (hr : r ∈ radii i) :
    Protected G C i (f ∘ move G C i r) := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hr
  let g := move G C i r
  have copy (x c) (h : c ∈ C i) (hd : d G x c ≤ r) : f (g x) = f c := by
    have hm := moved G C i (show inside G C i r x from ⟨c,h,hd⟩)
    apply ha _ hm.1 _ h
    have ht := tri G (g x) x c
    rw [d_comm G (g x) x] at ht
    change d G (g x) c ≤ _
    have hs : d G x (g x) ≤ r := hm.2
    omega
  constructor
  · intro x
    change f (g (neg x)) = !f (g x)
    by_cases h : inside G C i r x
    · rw [copy _ _ (hc.sym _ (moved G C i h).1) (by rw [d_neg]; exact (moved G C i h).2)]
      exact hp.1 _
    · have hn : ¬ inside G C i r (neg x) := by
        rintro ⟨c,hh,hd⟩
        exact h ⟨_,hc.sym c hh,by simpa using (d_neg G (neg x) c).le.trans hd⟩
      unfold g
      rw [still G C i hn,still G C i h,hp.1]
  · intro j hj c h u v hu hv
    change f (g u) = f (g v)
    rcases hj.eq_or_lt with rfl|lt
    · exact (copy u c h (hu.trans ((slack_small _).trans lo))).trans
        (copy v c h (hv.trans ((slack_small _).trans lo))).symm
    · have aux (x) (hx : d G x c ≤ 6*K j^2 + slack i) :
          d G (g x) c ≤ 6*K j^2 + slack (i+1) := by
        have ht := tri G (g x) x c
        rw [d_comm G (g x) x] at ht
        have hs : d G x (g x) ≤ r := short G C i r x
        have := slack_step i
        omega
      exact hp.2 j lt c h _ _ (aux _ hu) (aux _ hv)

lemma move_cost (x y : X V) :
    ∃ a : ℕ, ∀ r ∈ radii i,
      (∀ f, Aligned G C i f → f (move G C i r x) = f (move G C i r y)) ∨
      d G (move G C i r x) (move G C i r y) ≤
        d G x y + r*extra a (d G x y) r := by
  classical
  let P := fun r => K i ^ 5 ≤ r ∨ inside G C i r x ∨ inside G C i r y
  have hex : ∃ r, P r := ⟨_,Or.inl le_rfl⟩
  let a := Nat.find hex
  refine ⟨a,?_⟩
  intro r hr
  let u := move G C i r x
  let v := move G C i r y
  have hi := (mem_Ico.mp hr).2
  have hx : d G u x ≤ r := by rw [d_comm]; exact short G C i r x
  have hy : d G y v ≤ r := short G C i r y
  have h1 := tri G u x v
  have h2 := tri G x y v
  have big : d G u v ≤ d G x y + r*2 := by omega
  by_cases small : r < d G x y
  · right
    apply big.trans
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by simp [extra,small])) _
  have mid (h : inside G C i r x ∨ inside G C i r y)
      (hn : ¬(inside G C i r x ∧ inside G C i r y)) : 1 ≤ extra a (d G x y) r := by
    have le : a ≤ r := Nat.find_min' hex (.inr h)
    have stop : r < a + d G x y := by
      by_contra! ge
      apply hn
      have ha : P a := Nat.find_spec hex
      rcases ha with ht|⟨c,hc,hd⟩|⟨c,hc,hd⟩
      · omega
      · have ht := tri G y x c
        rw [d_comm G y x] at ht
        exact ⟨⟨c,hc,by omega⟩,⟨c,hc,by omega⟩⟩
      · have ht := tri G x y c
        exact ⟨⟨c,hc,by omega⟩,⟨c,hc,by omega⟩⟩
    simp [extra,small,le,stop]
  by_cases a1 : inside G C i r x
  · by_cases a2 : inside G C i r y
    · left
      intro f hf
      exact hf _ (moved G C i a1).1 _ (moved G C i a2).1
        (show d G u v ≤ _ by omega)
    · right
      have h := Nat.mul_le_mul_left r (mid (.inl a1) (fun hh => a2 hh.2))
      rw [still G C i a2]
      have ht := tri G u x y
      change d G u y ≤ _
      omega
  · right
    rw [still G C i a1]
    by_cases a2 : inside G C i r y
    · have h := Nat.mul_le_mul_left r (mid (.inr a2) (fun hh => a1 hh.1))
      change d G x v ≤ _
      omega
    · rw [still G C i a2]
      exact Nat.le_add_right _ _

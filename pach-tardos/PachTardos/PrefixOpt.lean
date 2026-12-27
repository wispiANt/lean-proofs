module

public import PachTardos.Reduce

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

lemma Solo.extend (h : Solo I r A) (b : Fin n) : Solo (insert b I) (r+1) (assemble b A A) := by
  have hs : ∀ E ∈ A, E ⊆ I := fun _ e => mem_powerset.mp (h.ground e)
  exact ⟨assemble_ground hs Subset.rfl,pair_assemble
    ⟨hs,hs,Subset.rfl,Subset.rfl,fun E e F f => Nat.le_succ_of_le (h.budget E e F f),
      fun E e F f => Nat.lt_succ_of_le (h.budget E e F f),fun E e F f => Nat.lt_succ_of_le (h.budget E e F f)⟩⟩

lemma solo_cylinder (hs : J ⊆ I) (hc : J.card = t+2*s) :
    Solo I (I.card-t) (Height.cylinder I J s) := by
  refine ⟨filter_subset _ _,?_⟩
  intro E e F f
  obtain ⟨e,he⟩ := mem_filter.mp e
  obtain ⟨f,hf⟩ := mem_filter.mp f
  have h := union_subset (mem_powerset.mp e) (mem_powerset.mp f)
  have hu : E ∪ F ⊆ (I \ J) ∪ ((J ∩ E) ∪ (J ∩ F)) := by
    intro j hj
    have hh := h hj
    simp only [mem_union,mem_sdiff,mem_inter] at hj ⊢
    tauto
  have h1 := (card_le_card hu).trans (card_union_le _ _)
  rw [card_sdiff_of_subset hs,hc] at h1
  have h2 := card_union_le (J ∩ E) (J ∩ F)
  have := card_le_card hs
  omega

lemma Peak.ge (hp : capped p) (h : Peak p I r A) (hv : Solo I r B) :
    score p I B ≤ score p I A :=
  mul_le_mul_of_nonneg_left (h.max _ hv) (factor_pos hp I).le

lemma Peak.lower (hp : capped p) (hn : m ≤ n)
    (h : Peak p (first n m) (m-t) A) (hs : t+2*s ≤ m) :
    G p t s ≤ score p (first n m) A := by
  have hv := solo_cylinder (first_sub hs) (first_card (hs.trans hn))
  rw [first_card hn] at hv
  have hh := h.ge hp hv
  rw [cylinder_score hp (first_sub hs)] at hh
  rwa [G,H,cut_mass hp]

lemma Peak.previous (hp : capped p) (hb : b ∉ I) (h : Peak p (insert b I) (r+1) A)
    (hs : Solo I r B) (he : score p (insert b I) A = score p I B) :
    Peak p I r B := by
  refine ⟨hs,fun X hx => ?_⟩
  have hh := h.ge hp (hx.extend b)
  rw [free_score hp hb hx.ground,he] at hh
  exact le_of_mul_le_mul_left hh (factor_pos hp _)

lemma Ready.drop (hp : capped p) (hb : b ∉ I) (h : Ready p (insert b I) (r+1) A)
    (he : plus b A = minus b A) : Ready p I r (plus b A) := by
  have hd := h.down hp
  have hh := (Height.inactive_iff hd).mpr he
  have hs : Solo I r (plus b A) :=
    ⟨fun _ e => mem_powerset.mpr (plus_ground h.ground _ e),
      Height.drop_feasible h.budget hd hh⟩
  refine ⟨h.previous hp hb hs ?_,h.shift_plus hb⟩
  have hv := free_score hp hb hs.ground
  rw [show assemble b (plus b A) (plus b A) = A by
    simpa only [← he] using split_id b A] at hv
  exact hv

def Listed (n t m : ℕ) (A : Family n) :=
  ∃ s, t+2*s ≤ m ∧ A = Height.cylinder (first n m) (first n (t+2*s)) s

lemma Listed.value (hp : capped p) (h : Listed n t m A) :
    ∃ s, t+2*s ≤ m ∧ score p (first n m) A = G p t s := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ⟨s,hs,by rw [cylinder_score hp (first_sub hs),G,H,cut_mass hp]⟩

def Classifies (p : Prob n) (t m : ℕ) :=
  ∀ A, Ready p (first n m) (m-t) A → Listed n t m A

lemma Classifies.bound (hp : capped p) (hn : m ≤ n) (ih : Classifies p t m)
    (h : Solo (first n m) (m-t) A) :
    ∃ s, t+2*s ≤ m ∧ score p (first n m) A ≤ G p t s := by
  obtain ⟨B,hb⟩ := ready_exists hp (first n m) (show m-t ≤ n by omega)
  obtain ⟨s,hs,he⟩ := (ih B hb).value hp
  exact ⟨s,hs,(hb.ge hp h).trans he.le⟩

lemma Classifies.free (hp : capped p) (ht : t ≤ m) (ih : Classifies p t m)
    (hb : b.val = m) (h : Ready p (first n (m+1)) (m+1-t) A)
    (he : plus b A = minus b A) : Listed n t (m+1) A := by
  subst m
  rw [first_step,show b.val+1-t = b.val-t+1 by omega] at h
  have hn : b ∉ first n b.val := by simp
  obtain ⟨s,hs,hh⟩ := ih _ (h.drop hp hn he)
  refine ⟨s,by omega,?_⟩
  rw [first_step]
  exact Height.lift_cylinder hn (first_sub hs) (h.down hp) ((Height.inactive_iff (h.down hp)).mpr he) hh
end PT

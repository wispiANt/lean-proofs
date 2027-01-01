module
public import ExtentGap.Bisect
noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {n : ℕ} {α : Type}

def Labels (p : (α → Bool) → Prop) (I : Finset α) :=
  ∀ g : α → Bool, ∃ f, p f ∧ ∀ x ∈ I, f x = g x

theorem affine_labels (d : ℕ) (A : Finset (Bits n)) (ha : 4^d ≤ A.card) :
    ∃ I ⊆ A, d+1 ≤ I.card ∧ Labels AffineBit I := by
  induction d generalizing A with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp ha
    refine ⟨{x},singleton_subset_iff.mpr hx, by simp, ?_⟩
    intro g
    exact ⟨fun _ => g x, by intro _ _ _; simp,by simp⟩
  | succ d ih =>
    rw [pow_succ] at ha
    obtain ⟨f,hX,hY⟩ := bisect A (by nlinarith [show 0 < 4^d by positivity])
    obtain ⟨I,hI,hc,hg⟩ := ih
      (A.filter fun x => f.1 x = false) (by omega)
    have hd : 0 < 4^d := by positivity
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A.filter fun x => f.1 x = true).card by omega)
    obtain ⟨hxa,hxt⟩ := mem_filter.mp hx
    have hx' : x ∉ I := fun h => Bool.false_ne_true (((mem_filter.mp (hI h)).2).symm.trans hxt)
    refine ⟨insert x I,insert_subset hxa (hI.trans (filter_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem hx']; omega
    intro g
    obtain ⟨u,hu,he⟩ := hg g
    by_cases h : u x = g x
    · exact ⟨u,hu,fun y hy => (mem_insert.mp hy).elim (fun e => e.symm ▸ h) (he y)⟩
    refine ⟨xorF u f.1,hu.xor f.2,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hyi
    · unfold xorF
      rw [hxt]
      revert h
      cases u y <;> cases g y <;> decide
    · simp [xorF,he y hyi,(mem_filter.mp (hI hyi)).2]

theorem quadratic_labels (d : ℕ) (A : Finset (Bits n)) (ha : 4^d ≤ A.card) :
    ∃ I ⊆ A, d*(d+1) ≤ 2 * I.card ∧ Labels Quadratic I := by
  induction d generalizing A with
  | zero =>
    exact ⟨∅,empty_subset _,by simp,fun _ => ⟨fun _ => false,fun _ _ _ _ => rfl,by simp⟩⟩
  | succ d ih =>
    rw [pow_succ] at ha
    obtain ⟨f,hX,hY⟩ := bisect A (by nlinarith [show 0 < 4^d by positivity])
    obtain ⟨I,hI,hc,hg⟩ := ih (A.filter fun x => f.1 x = false) (by omega)
    obtain ⟨J,hJ,hc',hg'⟩ := affine_labels d (A.filter fun x => f.1 x = true) (by omega)
    have hd : Disjoint I J := disjoint_left.mpr fun _ h h' =>
      Bool.false_ne_true (((mem_filter.mp (hI h)).2).symm.trans (mem_filter.mp (hJ h')).2)
    refine ⟨I ∪ J,union_subset (hI.trans (filter_subset _ _)) (hJ.trans (filter_subset _ _)),?_,?_⟩
    · rw [card_union_of_disjoint hd]; nlinarith
    intro g
    obtain ⟨q,hq,he⟩ := hg g
    obtain ⟨u,hu,he'⟩ := hg' (xorF q g)
    refine ⟨_,quadratic_xor hq (f.2.product hu),?_⟩
    intro x hx
    rcases mem_union.mp hx with h|h
    · simp [xorF,(mem_filter.mp (hI h)).2,he x h]
    · simp [xorF,(mem_filter.mp (hJ h)).2,he' x h]

def closure (S : Finset (Bits n)) := univ.filter fun x =>
  ∀ q, Quadratic q → (∀ y ∈ S, q y = false) → q x = false

theorem labels_le {S I : Finset (Bits n)} (hs : I ⊆ closure S) (hi : Labels Quadratic I) :
    I.card ≤ S.card := by
  choose q hq he using hi
  let f := fun g : I → Bool => fun x => if h : x ∈ I then g ⟨x,h⟩ else false
  let F := fun g : I → Bool => fun x : S => q (f g) x
  have hf : Function.Injective F := by
    intro g h hh
    have hz (y) (hy : y ∈ S) : xorF (q (f g)) (q (f h)) y = false := by
      have heq : q (f g) y = q (f h) y := congrFun hh ⟨y,hy⟩
      simp [xorF,heq]
    funext x
    have hx := (mem_filter.mp (hs x.property)).2 _ (quadratic_xor (hq _) (hq _)) hz
    simpa [xorF,he _ _ x.property,f,x.property] using hx
  have h := Fintype.card_le_of_injective F hf
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa using h

theorem closure_small {r : ℕ} (hr : 0 < r) {S : Finset (Bits n)} (hs : S.card ≤ r^2) :
    (closure S).card ≤ 2^(4*r) := by
  by_contra! h
  obtain ⟨I,hI,hc,hl⟩ := quadratic_labels (2*r) (closure S)
    (by rw [show 4 = 2^2 by decide,← pow_mul,← mul_assoc]; exact h.le)
  nlinarith [labels_le hI hl]

end ExtentGap

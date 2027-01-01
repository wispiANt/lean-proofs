module
public import ExtentGap.Basic
noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {ι : Type} [Fintype ι] {k j m r : ℕ}

/-- Read the coordinates from right to left, retaining their original order. -/
def keepLast (j : ℕ) (x : Bits k) : Bits j := fun i =>
  if h : k-j+i.val < k then x ⟨_,h⟩ else false

def keepFirst (j : ℕ) (x : Bits k) : Bits (k-j) := fun i =>
  x ⟨i.val,by omega⟩

theorem last_aff (j : ℕ) : AffineMap (keepLast (k := k) j) := by
  intro x y z
  funext i
  simp only [keepLast,add]
  split <;> rfl

theorem first_aff (j : ℕ) : AffineMap (keepFirst (k := k) j) := fun _ _ _ => rfl

theorem parts_eq (hj : j ≤ k) {x y : Bits k}
    (he : keepLast j x = keepLast j y) (hf : keepFirst j x = keepFirst j y) : x = y := by
  funext i
  by_cases h : i.val < k-j
  · exact congrFun hf ⟨_,h⟩
  have e := congrFun he ⟨i.val-(k-j),by omega⟩
  simp only [keepLast, show k-j+(i.val-(k-j)) = i.val by omega,Fin.isLt,↓reduceDIte] at e
  exact e

theorem last_fib (hj : j ≤ k) (y : Bits j) :
    (univ.filter fun x : Bits k => keepLast j x = y).card ≤ 2^(k-j) := by
  apply le_trans (card_le_card_of_injOn (t := univ) (keepFirst j) (fun _ _ => mem_univ _) ?_)
  · simp [Bits]
  intro x hx z hz h
  exact parts_eq hj ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm) h

def pref (j : ℕ) (X : ι → Bits k) := keepLast j ∘ X
def prefixes (S : Finset (ι → Bits k)) (j : ℕ) := S.image (pref j)
omit [Fintype ι] in
theorem pref_cut (h : j < k) (X : ι → Bits k) : cut (pref (j+1) X) = pref j X := by
  funext i c
  simp only [cut,pref,Function.comp_apply,Fin.tail,keepLast,Fin.val_succ,
    show k-(j+1)+(c.val+1) = k-j+c.val by omega]

theorem prefixes_end (S : Finset (ι → Bits k)) : prefixes S k = S := by
  have e : pref (ι := ι) (k := k) k = id := by
    funext X i c
    simp [pref,keepLast]
  simp [prefixes,e]

theorem prefixes_cut {S : Finset (ι → Bits k)} (h : j < k) :
    (prefixes S (j+1)).image cut = prefixes S j := by
  unfold prefixes
  rw [image_image]
  exact congrArg (fun f => S.image f) (funext (pref_cut h))
theorem balanced_comp {X : ι → Bits k} (hx : balanced X) {g : Bits k → Bits j}
    (hg : AffineMap g) : balanced (g ∘ X) :=
  fun f => hx ⟨_,cubic_comp hg f.2⟩

theorem lev_bal {S : Finset (ι → Bits k)} (hs : ∀ X ∈ S, balanced X)
    {Y} (hy : Y ∈ prefixes S j) : balanced Y := by
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
  exact balanced_comp (hs _ hx) (last_aff _)

theorem bal_same {S : Finset (ι → Bits k)} (hs : ∀ X ∈ S, balanced X) :
    ∀ X ∈ S, ∀ Y ∈ S, character X = character Y :=
  fun X hx Y hy => funext fun f => (hs X hx f).trans (hs Y hy f).symm

theorem lev_bound {S : Finset (ι → Bits k)} (hs : ∀ X ∈ S, balanced X)
    (ht : Fintype.card ι = 2*m) (hr : 0 < r) (hm : m ≤ r^2) (j : ℕ) :
    (prefixes S j).card ≤ 2^(j*m+4*m+8*r*m+j) :=
  same_bound _ (bal_same (fun _ h => lev_bal hs h)) ht.le hr hm

theorem lev_tail {S : Finset (ι → Bits k)} (hs : ∀ X ∈ S, balanced X)
    {w : ℕ} (hj : j ≤ k) (hl : ∀ X ∈ prefixes S j, Fintype.card ι ≤ qr X + w) :
    S.card ≤ 2^((k-j)*w) * (prefixes S j).card := by
  suffices ∀ t, j ≤ t → t ≤ k →
      (prefixes S t).card ≤ 2^((t-j)*w) * (prefixes S j).card ∧
      ∀ X ∈ prefixes S t, Fintype.card ι ≤ qr X + w by
    simpa only [prefixes_end] using (this k hj le_rfl).1
  intro t h
  induction t, h using Nat.le_induction with
  | base => intro _; exact ⟨by simp,hl⟩
  | succ t h ih =>
    intro htk
    obtain ⟨hb,he⟩ := ih (by omega)
    rw [← prefixes_cut htk] at hb he
    constructor
    · rw [show t+1-j = 1+(t-j) by omega,add_mul,one_mul,pow_add,mul_assoc]
      apply by_image _ cut hb
      exact fun X hx => next_same _ (bal_same (fun _ h => lev_bal hs h)) X (he X hx)
    intro X hx
    exact (he _ (mem_image_of_mem cut hx)).trans
      (Nat.add_le_add_right (Submodule.finrank_mono (square_cut_le X)) _)

theorem lev_low {S : Finset (ι → Bits k)} (hs : ∀ X ∈ S, balanced X)
    (ht : Fintype.card ι = 2*m) (hr : 0 < r) (hm : m ≤ r^2)
    {w : ℕ} (hw : w ≤ m) (hj : j ≤ k) (hl : ∀ X ∈ S, qr (pref j X) ≤ w) :
    S.card ≤ 2^((k-j)*m+4*m+8*r*m+(k-j)) * 2^(2*m+4*r*(2*m)+j*w) := by
  apply by_image S (pref j)
  · rw [← ht]
    apply low_image _ _ hr (hw.trans hm)
    intro Y hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    exact hl _ hx
  intro Y _
  let T := S.filter fun X => pref j X = Y
  let f := fun X : ι → Bits k => keepFirst j ∘ X
  have he : Set.InjOn f T := by
    intro X hx Z hz h
    have e := (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
    exact funext fun i => parts_eq hj (congrFun e i) (congrFun h i)
  change T.card ≤ _
  rw [← card_image_of_injOn he]
  apply same_bound _ (bal_same _) ht.le hr hm
  intro U hu
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hu
  exact balanced_comp (hs _ (mem_filter.mp hx).1) (first_aff _)
end ExtentGap

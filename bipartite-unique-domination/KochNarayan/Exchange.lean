module

public import Perfect

@[expose] public section

namespace KN
open Finset
open scoped Classical
noncomputable section

def bit (p : Prop) : ℤ := if p then 1 else 0
@[simp] lemma yes {p : Prop} (h : p) : bit p = 1 := if_pos h
@[simp] lemma no {p : Prop} (h : ¬p) : bit p = 0 := if_neg h
lemma bit_nn (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> decide
lemma bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> decide

variable {V : Type} [Fintype V]

/-- Unrestricted input graph. No structural condition on the minimum set. -/
structure Net (V : Type) where
  G : V → V → Prop
  col : V → Bool
  D : Finset V
  sym : ∀ {x y}, G x y → G y x
  bip : ∀ {x y}, G x y → col x ≠ col y
  live : ∀ x, ∃ y, G x y
  dom : Perfect.Dom G D
  uniq : ∀ S, Perfect.Dom G S → S.card ≤ D.card → S = D

namespace Net
variable (M : Net V)

def A (c : Bool) := M.D.filter fun i => M.col i = c
def U (c : Bool) := univ.filter fun x => x ∉ M.D ∧ M.col x ≠ c
def I (x : V) := M.D.filter (M.G x)
def pool (i : V) := univ.filter fun x => x ∉ M.D ∧ M.I x = {i}
def X (c : Bool) := (M.U c).filter fun x => 2 ≤ (M.I x).card
def full (x i : V) := ∀ v ∈ M.pool i, M.G x v
def covers (T : Finset V) (z : V) := ∃ x ∈ T, z = x ∨ M.G z x
def isPerfect := (∀ i ∈ M.D, ∀ j ∈ M.D, ¬M.G i j) ∧
  ∀ x ∉ M.D, ∃! i, i ∈ M.D ∧ M.G x i

variable {M} {c : Bool} {x y i j v w : V}

omit [Fintype V] in
@[simp] lemma ma : i ∈ M.A c ↔ i ∈ M.D ∧ M.col i = c := mem_filter
@[simp] lemma mu : x ∈ M.U c ↔ x ∉ M.D ∧ M.col x ≠ c := by simp [U]
omit [Fintype V] in
@[simp] lemma mi : i ∈ M.I x ↔ i ∈ M.D ∧ M.G x i := mem_filter
@[simp] lemma mp : x ∈ M.pool i ↔ x ∉ M.D ∧ M.I x = {i} := by simp [pool]
@[simp] lemma mx : x ∈ M.X c ↔ x ∈ M.U c ∧ 2 ≤ (M.I x).card := mem_filter

lemma home (hx : x ∈ M.pool i) : i ∈ M.I x := by rw [(mp.mp hx).2]; simp
lemma parent (hx : x ∈ M.pool i) : M.G x i := (mi.mp (home hx)).2
lemma inside (hx : x ∈ M.U c) : M.I x ⊆ M.A c := by
  intro k hk
  obtain ⟨hd,hg⟩ := mi.mp hk
  have := (mu.mp hx).2
  exact ma.mpr ⟨hd,(show ∀ p q r : Bool, p ≠ q → p ≠ r → q = r by decide) _ _ _ (M.bip hg) this⟩

lemma poolU (hi : i ∈ M.A c) (hx : x ∈ M.pool i) : x ∈ M.U c :=
  mu.mpr ⟨(mp.mp hx).1,by rw [← (ma.mp hi).2]; exact M.bip (parent hx)⟩

omit [Fintype V] in
lemma existsI (hx : x ∉ M.D) : (M.I x).Nonempty := by
  obtain ⟨i,hi,e⟩ := M.dom x
  exact ⟨i,mi.mpr ⟨hi,e.resolve_left (fun h => hx (h.symm ▸ hi))⟩⟩

lemma exchange {R T : Finset V} (hne : R.Nonempty) (sub : R ⊆ M.D)
    (out : ∀ x ∈ T, x ∉ M.D) (budget : T.card ≤ R.card)
    (roots : ∀ i ∈ R, M.covers T i ∨ ∃ j ∈ M.D \ R, M.G i j) :
    ∃ z, z ∉ M.D ∧ M.I z ⊆ R ∧ ¬M.covers T z := by
  by_contra! h
  have d : Perfect.Dom M.G ((M.D \ R) ∪ T) := by
    intro z
    have lift : M.covers T z → ∃ y ∈ (M.D \ R) ∪ T, z = y ∨ M.G z y := by
      rintro ⟨y,hy,e⟩
      exact ⟨y,mem_union_right _ hy,e⟩
    by_cases hd : z ∈ M.D
    · by_cases hr : z ∈ R
      · rcases roots z hr with e|⟨j,hj,g⟩
        · exact lift e
        exact ⟨j,mem_union_left _ hj,.inr g⟩
      exact ⟨z,mem_union_left _ (mem_sdiff.mpr ⟨hd,hr⟩),.inl rfl⟩
    by_cases e : M.I z ⊆ R
    · exact lift (h z hd e)
    obtain ⟨i,hi,hn⟩ := not_subset.mp e
    exact ⟨i,mem_union_left _ (mem_sdiff.mpr ⟨(mi.mp hi).1,hn⟩),.inr (mi.mp hi).2⟩
  have e := M.uniq _ d ((card_union_le ..).trans (by
    have := card_sdiff_add_card_eq_card sub
    omega))
  obtain ⟨i,hi⟩ := hne
  have he : i ∈ (M.D \ R) ∪ T := e.symm ▸ sub hi
  rcases mem_union.mp he with hz|hz
  · exact (mem_sdiff.mp hz).2 hi
  exact out _ hz (sub hi)

lemma single (hi : i ∈ M.D) (hx : x ∉ M.D)
    (h : M.G i x ∨ ∃ j ∈ M.D, M.G i j) :
    ∃ z ∈ M.pool i, z ≠ x ∧ ¬M.G x z := by
  obtain ⟨z,hz,sub,ne⟩ := exchange (M:=M) (R:={i}) (T:={x})
    (singleton_nonempty _) (singleton_subset_iff.mpr hi) (by simpa) (by simp) (by
      simp only [mem_singleton, forall_eq]
      rcases h with e|⟨j,hj,e⟩
      · exact .inl ⟨x,by simp,.inr e⟩
      exact .inr ⟨j,mem_sdiff.mpr ⟨hj,by
        simp; intro he; subst j; exact M.bip e rfl⟩,e⟩)
  have eq : M.I z = {i} := by
    obtain ⟨j,hj⟩ := existsI hz
    have := mem_singleton.mp (sub hj)
    exact Subset.antisymm sub (singleton_subset_iff.mpr (this ▸ hj))
  exact ⟨z,mp.mpr ⟨hz,eq⟩,fun e => ne ⟨x,by simp,.inl e⟩,
    fun e => ne ⟨x,by simp,.inr (M.sym e)⟩⟩

lemma two (hi : i ∈ M.D) : 2 ≤ (M.pool i).card := by
  obtain ⟨x,e⟩ := M.live i
  have h : (M.pool i).Nonempty := by
    by_cases hx : x ∈ M.D
    · obtain ⟨z,hz,sub,_⟩ := exchange (M:=M) (R:={i}) (T:=∅)
        (singleton_nonempty _) (singleton_subset_iff.mpr hi) (by simp) (by simp) (by
          simp only [mem_singleton,forall_eq]
          exact .inr ⟨x,mem_sdiff.mpr ⟨hx,by
            simp; intro he; subst x; exact M.bip e rfl⟩,e⟩)
      obtain ⟨j,hj⟩ := existsI hz
      have := mem_singleton.mp (sub hj)
      exact ⟨z,mp.mpr ⟨hz,Subset.antisymm sub (singleton_subset_iff.mpr (this ▸ hj))⟩⟩
    obtain ⟨z,hz,_⟩ := single hi hx (.inl e)
    exact ⟨z,hz⟩
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,hw,ne,_⟩ := single hi (mp.mp hz).1 (.inl (M.sym (parent hz)))
  exact one_lt_card.mpr ⟨w,hw,z,hz,ne⟩

lemma edgeMiss (hi : i ∈ M.D) (hj : j ∈ M.D) (e : M.G i j) (hx : x ∉ M.D) :
    ¬M.full x i := by
  obtain ⟨z,hz,_,ne⟩ := single hi hx (.inr ⟨j,hj,e⟩)
  exact fun h => ne (h z hz)

/-- Replacing two centers while covering both private pools forces an
uncovered vertex with exactly these two center neighbors. -/
lemma pair (hi : i ∈ M.D) (hj : j ∈ M.D) (ne : i ≠ j) (hx : x ∉ M.D) (hy : y ∉ M.D)
    (roots : ∀ k ∈ ({i,j} : Finset V), M.covers {x,y} k ∨ ∃ l ∈ M.D \ {i,j}, M.G k l)
    (pi : ∀ z ∈ M.pool i, M.covers {x,y} z)
    (pj : ∀ z ∈ M.pool j, M.covers {x,y} z) :
    ∃ w, w ∉ M.D ∧ M.I w = {i,j} ∧ w ≠ x ∧ w ≠ y ∧ ¬M.G x w ∧ ¬M.G y w := by
  obtain ⟨w,hw,h,n⟩ := exchange (M:=M) (R:={i,j}) (T:={x,y})
    (by simp) (by intro z hz; simp at hz; grind) (by simp [hx,hy]) (by
      have := card_insert_le x ({y} : Finset V)
      simp [ne] at this ⊢
      exact this) roots
  have both : M.I w = {i,j} := by
    obtain ⟨k,hk⟩ := existsI hw
    have ii : i ∈ M.I w := by
      by_contra ni
      apply n; apply pj; apply mp.mpr; refine ⟨hw,?_⟩
      ext t; have ht := @h t; simp at ht
      have := h hk; simp at this; grind
    have jj : j ∈ M.I w := by
      by_contra nj
      apply n; apply pi; apply mp.mpr; refine ⟨hw,?_⟩
      ext t; have ht := @h t; simp at ht
      have := h hk; simp at this; grind
    exact Subset.antisymm h (by intro z hz; simp at hz; grind)
  exact ⟨w,hw,both,fun e => n ⟨x,by simp,.inl e⟩,fun e => n ⟨y,by simp,.inl e⟩,
    fun e => n ⟨x,by simp,.inr (M.sym e)⟩,fun e => n ⟨y,by simp,.inr (M.sym e)⟩⟩

lemma opposite (hi : i ∈ M.A c) (hj : j ∈ M.A (!c))
    (hx : x ∉ M.D) (hy : y ∉ M.D) (ex : M.G x i) (ey : M.G y j)
    (pi : ∀ z ∈ M.pool i, z ≠ x → M.G y z)
    (pj : ∀ z ∈ M.pool j, z ≠ y → M.G x z) : False := by
  obtain ⟨di,ci⟩ := ma.mp hi
  obtain ⟨dj,cj⟩ := ma.mp hj
  obtain ⟨w,_,hw,_⟩ := pair di dj (by grind) hx hy (by
    intro k hk
    simp at hk
    rcases hk with rfl|rfl
    · exact .inl ⟨x,by simp,.inr (M.sym ex)⟩
    exact .inl ⟨y,by simp,.inr (M.sym ey)⟩) (by
    intro z hz
    by_cases e : z = x
    · exact ⟨x,by simp,.inl e⟩
    exact ⟨y,by simp,.inr (M.sym (pi z hz e))⟩) (by
    intro z hz
    by_cases e : z = y
    · exact ⟨y,by simp,.inl e⟩
    exact ⟨x,by simp,.inr (M.sym (pj z hz e))⟩)
  have := M.bip (mi.mp (show i ∈ M.I w by rw [hw]; simp)).2
  have := M.bip (mi.mp (show j ∈ M.I w by rw [hw]; simp)).2
  grind

lemma same (hx : x ∈ M.X c) (hi : i ∈ M.I x) (hj : j ∈ M.I x) (ne : i ≠ j)
    (hv : v ∉ M.D) (fi : M.full v i) (fj : M.full v j) :
    ∃ w ∈ M.X c, M.I w = {i,j} ∧ w ≠ x ∧ ¬M.G v w := by
  obtain ⟨di,ei⟩ := mi.mp hi
  obtain ⟨dj,ej⟩ := mi.mp hj
  obtain ⟨w,hw,eq,nw,_,_,miss⟩ := pair di dj ne (mu.mp (mx.mp hx).1).1 hv (by
    intro k hk
    simp at hk
    exact .inl ⟨x,by simp,.inr (M.sym (by rcases hk with rfl|rfl <;> assumption))⟩)
    (fun z hz => ⟨v,by simp,.inr (M.sym (fi z hz))⟩)
    (fun z hz => ⟨v,by simp,.inr (M.sym (fj z hz))⟩)
  have e := M.bip (mi.mp (show i ∈ M.I w by rw [eq]; simp)).2
  rw [(ma.mp (inside (mx.mp hx).1 hi)).2] at e
  exact ⟨w,mx.mpr ⟨mu.mpr ⟨hw,e⟩,by simp [eq,ne]⟩,eq,nw,miss⟩

end Net
end
end KN

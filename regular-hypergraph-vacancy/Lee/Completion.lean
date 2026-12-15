module

public import Lee.Grid

@[expose] public section

namespace Lee.Completion
open Finset

variable {α Y L : Type} [DecidableEq α] [Fintype Y] [DecidableEq Y] [DecidableEq L]
  {q R : ℕ} {V : Finset α} {H : Finset (Finset α)} {U : Finset (α × ℕ)}

def units (V : Finset α) (H : Finset (Finset α)) (R : ℕ) :=
  V.biUnion fun v => (range (R - deg H v)).image (Prod.mk v)

lemma mem_units {v : α} {i : ℕ} :
    (v,i) ∈ units V H R ↔ v ∈ V ∧ i < R - deg H v := by
  simp [units]

lemma unit_count (V : Finset α) (H : Finset (Finset α)) (R : ℕ) :
    (units V H R).card = deficit V H R := by
  unfold units
  rw [card_biUnion]
  · unfold deficit
    exact sum_congr rfl fun v _ => by
      rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), card_range]
  · intro v _ w _ h
    apply disjoint_left.mpr
    intro x hv hw
    obtain ⟨_,_,rfl⟩ := mem_image.mp hv
    obtain ⟨_,_,he⟩ := mem_image.mp hw
    exact h (congrArg Prod.fst he.symm)

lemma unit_fiber {v : α} (hv : v ∈ V) (H : Finset (Finset α)) (R : ℕ) :
    ((units V H R).filter fun u => v = u.1).card = R - deg H v := by
  have h : (units V H R).filter (fun u => v = u.1) =
      (range (R - deg H v)).image (Prod.mk v) := by
    ext ⟨w,i⟩
    simp [mem_units]
    aesop
  rw [h,card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he),card_range]

abbrev Vertex (α Y L : Type) := (Y × α) ⊕ ((α × ℕ) × L)

def old (y : Y) (e : Finset α) : Finset (Vertex α Y L) :=
  e.image fun v => Sum.inl (y,v)

def extra (G : Grid Y L q R) (y : Y) (u : α × ℕ) : Finset (Vertex α Y L) :=
  insert (Sum.inl (y,u.1)) ((G.through y).image fun l => Sum.inr (u,l))

def base (Y L : Type) [DecidableEq Y] [DecidableEq L] [Fintype Y] (H : Finset (Finset α)) :=
  (univ ×ˢ H).image fun p : Y × Finset α => old (L := L) p.1 p.2

def added (G : Grid Y L q R) (U : Finset (α × ℕ)) :=
  (univ ×ˢ U).image fun p : Y × (α × ℕ) => extra G p.1 p.2

def graph (G : Grid Y L q R) (H : Finset (Finset α)) (U : Finset (α × ℕ)) :=
  base Y L H ∪ added G U

def vertices (G : Grid Y L q R) (V : Finset α) (U : Finset (α × ℕ)) :=
  ((univ : Finset Y) ×ˢ V).disjSum (U ×ˢ G.lines)

variable (G : Grid Y L q R)

omit [Fintype Y] in
@[simp] lemma old_mem {y z : Y} {e : Finset α} {v : α} :
    Sum.inl (z,v) ∈ old (L := L) y e ↔ z = y ∧ v ∈ e := by
  simp [old, eq_comm, and_comm]

omit [Fintype Y] in
@[simp] lemma old_not {y : Y} {e : Finset α} {a : (α × ℕ) × L} :
    Sum.inr a ∉ old y e := by simp [old]

@[simp] lemma extra_left {y z : Y} {u : α × ℕ} {v : α} :
    Sum.inl (z,v) ∈ extra G y u ↔ z = y ∧ v = u.1 := by simp [extra]

@[simp] lemma extra_right {y : Y} {u w : α × ℕ} {l : L} :
    Sum.inr (w,l) ∈ extra G y u ↔ w = u ∧ l ∈ G.through y := by
  simp [extra, eq_comm, and_comm]

lemma extra_size (y : Y) (u : α × ℕ) : (extra G y u).card = q+1 := by
  unfold extra
  rw [card_insert_of_notMem (by simp), card_image_of_injective _ (by
    intro a b h; simpa using h), G.size]

lemma old_inj (g : LinearOn V H (q+1)) :
    Set.InjOn (fun p : Y × Finset α => old (L := L) p.1 p.2) ↑((univ : Finset Y) ×ˢ H) := by
  rintro ⟨y,e⟩ he ⟨z,f⟩ _ h
  change old (L := L) y e = old z f at h
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by rw [g.uniform e (mem_product.mp he).2]; omega)
  have hy := (old_mem.mp (h ▸ (old_mem.mpr ⟨rfl,hv⟩ : Sum.inl (y,v) ∈ old (L := L) y e) :
    Sum.inl (y,v) ∈ old (L := L) z f)).1
  subst z
  exact Prod.ext rfl (image_injective (f := fun v : α => (Sum.inl (y,v) : Vertex α Y L))
    (by intro a b hab; simpa using hab) h)

lemma extra_inj (hq : 0 < q) :
    Function.Injective (fun p : Y × (α × ℕ) => extra G p.1 p.2) := by
  rintro ⟨y,u⟩ ⟨z,w⟩ h
  change extra G y u = extra G z w at h
  have hy : Sum.inl (y,u.1) ∈ extra G z w := h ▸ (by simp : Sum.inl (y,u.1) ∈ extra G y u)
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (G.through y).card by rw [G.size]; exact hq)
  have hw : Sum.inr (u,l) ∈ extra G z w := by rw [← h]; simp [hl]
  exact Prod.ext (extra_left G |>.mp hy).1 (extra_right G |>.mp hw).1

lemma separate (hq : 0 < q) : Disjoint (base Y L H) (added G U) := by
  apply disjoint_left.mpr
  intro e he ha
  obtain ⟨⟨y,b⟩,_,rfl⟩ := mem_image.mp he
  obtain ⟨⟨z,u⟩,_,h⟩ := mem_image.mp ha
  change extra G z u = old y b at h
  · obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (G.through z).card by rw [G.size]; exact hq)
    have hw : Sum.inr (u,l) ∈ old y b := by rw [← h]; simp [hl]
    exact old_not hw

lemma counted_degree (hq : 0 < q) (g : LinearOn V H (q+1)) (x : Vertex α Y L) :
    deg (graph G H U) x =
    ((univ ×ˢ H).filter (fun p : Y × Finset α => x ∈ old p.1 p.2)).card +
    ((univ ×ˢ U).filter (fun p : Y × (α × ℕ) => x ∈ extra G p.1 p.2)).card := by
  unfold deg graph
  rw [filter_union, card_union_of_disjoint ((separate G hq).mono (filter_subset _ _)
    (filter_subset _ _))]
  unfold base added
  rw [filter_image, filter_image, card_image_of_injOn ((old_inj g).mono
    (coe_subset.mpr (filter_subset _ _))), card_image_of_injective _ (extra_inj G hq)]

lemma degree (hq : 0 < q) (g : LinearOn V H (q+1)) (cap : ∀ v ∈ V, deg H v ≤ R)
    (x : Vertex α Y L) (hx : x ∈ vertices G V (units V H R)) :
    deg (graph G H (units V H R)) x = R := by
  rw [counted_degree G hq g]
  obtain ⟨y,v⟩ | ⟨u,l⟩ := x
  · have hv := (mem_product.mp (inl_mem_disjSum.mp hx)).2
    simp only [old_mem, extra_left]
    rw [filter_product (fun z => y = z) (fun e => v ∈ e),
      filter_product (fun z => y = z) (fun u : α × ℕ => v = u.1), card_product, card_product,
      unit_fiber hv]
    have he : univ.filter (fun z => y = z) = {y} := by ext; simp [eq_comm]
    rw [he, card_singleton, one_mul, one_mul]
    exact Nat.add_sub_of_le (cap v hv)
  · obtain ⟨hu,hl⟩ := mem_product.mp (inr_mem_disjSum.mp hx)
    simp only [old_not, filter_false, card_empty, zero_add, extra_right]
    have he : (units V H R).filter (fun w => u = w) = {u} := by ext; simp; aesop
    simp_rw [and_comm (a := u = _)]
    rw [filter_product (fun y => l ∈ G.through y) (fun w => u = w), card_product, he,
      G.regular l hl, card_singleton, mul_one]

lemma linear_extra (y z : Y) (u w : α × ℕ) (hne : extra G y u ≠ extra G z w) :
    (extra G y u ∩ extra G z w).card ≤ 1 := by
  apply card_le_one_iff.mpr
  rintro (⟨a,v⟩ | ⟨b,l⟩) (⟨c,s⟩ | ⟨d,r⟩) ha hb <;>
    simp only [mem_inter, extra_left, extra_right, Sum.inl.injEq, Prod.mk.injEq,
      Sum.inr.injEq] at *
  · exact ⟨ha.1.1.trans hb.1.1.symm,ha.1.2.trans hb.1.2.symm⟩
  · exact (hne (by rw [← ha.1.1, ← ha.2.1, ← hb.1.1, ← hb.2.1])).elim
  · exact (hne (by rw [← hb.1.1, ← hb.2.1, ← ha.1.1, ← ha.2.1])).elim
  · have hy : y ≠ z := fun h => hne (by rw [h, ← ha.1.1, ← ha.2.1])
    exact ⟨ha.1.1.trans hb.1.1.symm, card_le_one_iff.mp (G.unique y z hy)
      (mem_inter.mpr ⟨ha.1.2,ha.2.2⟩) (mem_inter.mpr ⟨hb.1.2,hb.2.2⟩)⟩

lemma mixed (y z : Y) (e : Finset α) (u : α × ℕ) :
    (old y e ∩ extra G z u).card ≤ 1 := by
  apply card_le_one_iff.mpr
  rintro (⟨a,v⟩ | b) (⟨c,s⟩ | d) ha hb <;> simp at ha hb
  exact congrArg Sum.inl (Prod.ext (ha.2.1.trans hb.2.1.symm) (ha.2.2.trans hb.2.2.symm))

lemma linear (g : LinearOn V H (q+1)) (e : Finset (Vertex α Y L)) (he : e ∈ graph G H U)
    (f : Finset (Vertex α Y L)) (hf : f ∈ graph G H U) (hne : e ≠ f) : (e ∩ f).card ≤ 1 := by
  rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf <;>
    obtain ⟨⟨y,a⟩,ha,rfl⟩ := mem_image.mp he <;>
    obtain ⟨⟨z,b⟩,hb,rfl⟩ := mem_image.mp hf
  · apply card_le_one_iff.mpr
    rintro (⟨i,v⟩ | c) (⟨j,w⟩ | d) hi hj <;> simp at hi hj
    have hy := hi.1.1.symm.trans hi.2.1
    have hn : a ≠ b := fun h => hne (by simp [h,hy])
    exact congrArg Sum.inl (Prod.ext (hi.1.1.trans hj.1.1.symm)
      (card_le_one_iff.mp (g.linear a (mem_product.mp ha).2 b (mem_product.mp hb).2 hn)
        (mem_inter.mpr ⟨hi.1.2,hi.2.2⟩) (mem_inter.mpr ⟨hj.1.2,hj.2.2⟩)))
  · exact mixed G y z a b
  · rw [inter_comm]; exact mixed G z y b a
  · exact linear_extra G y z a b hne

theorem regular (hq : 0 < q) (g : LinearOn V H (q+1)) (cap : ∀ v ∈ V, deg H v ≤ R) :
    Regular (vertices G V (units V H R)) (graph G H (units V H R)) (q+1) R where
  edges e he := by
    rcases mem_union.mp he with he|he
    · obtain ⟨⟨y,a⟩,ha,rfl⟩ := mem_image.mp he
      intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      exact inl_mem_disjSum.mpr (mem_product.mpr ⟨mem_univ _,g.edges a (mem_product.mp ha).2 hv⟩)
    · obtain ⟨⟨y,u⟩,hu,rfl⟩ := mem_image.mp he
      have hum := (mem_product.mp hu).2
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact inl_mem_disjSum.mpr (mem_product.mpr ⟨mem_univ _,(mem_units.mp hum).1⟩)
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
      exact inr_mem_disjSum.mpr (mem_product.mpr ⟨hum,G.sub y hl⟩)
  uniform e he := by
    rcases mem_union.mp he with he|he
    · obtain ⟨⟨y,a⟩,ha,rfl⟩ := mem_image.mp he
      unfold old
      rw [card_image_of_injective _ (by intro i j h; simpa using h)]
      exact g.uniform a (mem_product.mp ha).2
    · obtain ⟨⟨y,u⟩,_,rfl⟩ := mem_image.mp he
      exact extra_size G y u
  linear := linear G g
  degree := degree G hq g cap

end Lee.Completion

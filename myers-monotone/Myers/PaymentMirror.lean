module

public import Myers.WordFlip

@[expose] public section

/-! Reflection interchanges the two components of a profile as well as
the two unit witnesses. The charge table need only be symmetric as a set.
This argument is used when every charge row has pair count at most M. -/
namespace Myers.Payment.Mirror
open Word.Mirror

variable {n x : ℕ} {a : List ℕ}

def swap (v : Profile) : Profile := ⟨v.b,v.a,v.s,v.r⟩

theorem swap_m (v : Profile) : (swap v).m = v.m := Nat.add_comm _ _

theorem swap_compat {v w : Profile} (hc : Compatible v w) : Compatible (swap v) (swap w) := by
  rcases hc with ⟨ha,hb,hr,hs,har,hbs⟩
  exact ⟨hb,ha,hs,hr,hbs,har⟩

def Opposite (n : ℕ) (r s : ℕ → ℕ → Bool) :=
  ∀ x < n, ∀ y < n, s (pt n x) (pt n y) = r x y

theorem low_high (n : ℕ) : Opposite n above below :=
  fun _ hx _ hy => by simp [above, below, lt_pt hy hx]

theorem high_low (n : ℕ) : Opposite n below above :=
  fun _ hx _ hy => by simp [above, below, lt_pt hx hy]

variable {r s : ℕ → ℕ → Bool}

theorem filt (h : Opposite n r s) (hx : x < n) (ha : Bounded n a) :
    (a.map (pt n)).filter (s (pt n x)) = (a.filter (r x)).map (pt n) := by
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun y hy => h x hx y (ha y hy)

theorem pairs (h : Opposite n r s) (ha : Bounded n a) :
    edges s (a.map (pt n)) = edges r a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.map_cons, edges, edges, ih ha.tail, filt h ha.head ha.tail, List.length_map]

theorem tris (h : Opposite n r s) (ha : Bounded n a) :
    triangles s (a.map (pt n)) = triangles r a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.map_cons, triangles, triangles, ih ha.tail, filt h ha.head ha.tail,
      pairs h (fun _ hz => ha.tail _ (List.mem_filter.mp hz).1)]

theorem sides (hx : x < n) (ha : Bounded n a) (hm : x ∉ a) :
    left (pt n x) (a.map (pt n)) = (right x a).map (pt n) ∧
    right (pt n x) (a.map (pt n)) = (left x a).map (pt n) := by
  have hm' : pt n x ∉ a.map (pt n) := by
    intro h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    have := ha y hy
    unfold pt at he
    exact hm (by rwa [show x = y by omega])
  rw [right_eq hm, right_eq hm']
  exact ⟨filt (low_high n) hx ha, filt (high_low n) hx ha⟩

theorem reflected_profile (hx : x < n) (ha : Bounded n a) (hm : x ∉ a) :
    profile (pt n x) (a.map (pt n)) = swap (profile x a) := by
  have hl : Bounded n (left x a) := fun y hy => ha y (List.mem_filter.mp hy).1
  have hr : Bounded n (right x a) := fun y hy => ha y (List.mem_filter.mp hy).1
  obtain ⟨h₁,h₂⟩ := sides hx ha hm
  unfold profile
  rw [h₁,h₂, pairs (low_high n) hr, pairs (high_low n) hl,
    tris (low_high n) hr, tris (high_low n) hl]
  rfl

theorem reflected_witness (j : ℕ) (h : Opposite n r s) (hx : x < n) (ha : Bounded n a) :
    witness s (pt n x) j (a.map (pt n)) = witness r x j a := by
  induction a with
  | nil => rfl
  | cons y a ih =>
    rw [List.map_cons, witness, witness, ih ha.tail, h x hx y ha.head, ← List.map_reverse,
      ← List.map_take, List.any_map]
    have he : ((a.reverse.take j).any (s (pt n y) ∘ pt n)) =
        ((a.reverse.take j).any (r y)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Function.comp_apply]
      exact exists_congr fun z => and_congr_right fun hz => by
        rw [h y ha.head z (ha.tail.rev _ (List.mem_of_mem_take hz))]
    rw [he]

theorem reflected_unit (T : ℕ) (hx : x < n) (ha : Bounded n a) (hm : x ∉ a) (v : Profile) :
    unit T (pt n x) (a.map (pt n)) (swap v) = unit T x a v := by
  obtain ⟨h₁,h₂⟩ := sides hx ha hm
  have he (j : ℕ) :
      unitAt T j (pt n x) (a.map (pt n)) (swap v) = unitAt T j x a v := by
    simp only [unitAt, swap, h₁, h₂, List.length_map, reflected_witness j (low_high n) hx ha,
      reflected_witness j (high_low n) hx ha]
    exact Bool.or_comm _ _
  rw [unit, unit, he, he]

def Closed (opts : Table) := ∀ e ∈ opts, (swap e.1,e.2) ∈ opts

theorem reflected_net (f : ℕ → ℕ) (u u' : Profile → ℕ) (hf : Antitone f) (v : Profile) (opts : Table)
    (hu : ∀ w : Profile, u' (swap w) = u w) (hc : Closed opts) :
    net f u v opts ≤ net f u' (swap v) opts := by
  have hb : baseline f u v ≤ net f u' (swap v) opts := by
    suffices h : baseline f u' (swap v) ≤ net f u' (swap v) opts by
      simpa [baseline,swap_m,hu] using h
    clear hc
    induction opts with
    | nil => exact le_rfl
    | cons e l ih =>
      obtain ⟨w,z⟩ := e
      rw [net]; dsimp only; split <;> omega
  suffices hh : ∀ l : Table, l ⊆ opts → net f u v l ≤ net f u' (swap v) opts by
    exact hh _ (by simp)
  intro l
  induction l with
  | nil => exact fun _ => hb
  | cons e l ih =>
    obtain ⟨w,z⟩ := e
    intro hl
    specialize ih (fun _ he => hl (List.mem_cons_of_mem _ he))
    rw [net]
    split
    · rename_i h
      apply max_le ih
      have ht : (swap w,z) ∈ opts := hc _ (hl List.mem_cons_self)
      have hs := net_bound f hf u' _ _ (swap_compat h) z opts
        (Or.inr ⟨z,ht,le_rfl⟩)
      rw [swap_m, hu] at hs
      omega
    · exact ih

theorem reflected_scores (h : ℕ) {opts : Table} (hc : Closed opts)
    (ha : Bounded n a) (hd : a.Nodup) :
    scores h opts a ≤ scores h opts (a.map (pt n)) := by
  induction a with
  | nil => exact le_rfl
  | cons y a ih =>
    rw [List.nodup_cons] at hd
    rw [List.map_cons, scores, scores, reflected_profile ha.head ha.tail hd.1]
    exact Nat.add_le_add
      (reflected_net _ _ _ (Word.credit_anti h _) _ _ (reflected_unit _ ha.head ha.tail hd.1) hc)
      (ih ha.tail hd.2)

end Myers.Payment.Mirror

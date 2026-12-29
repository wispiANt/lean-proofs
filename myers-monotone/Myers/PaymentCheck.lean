module

public import Myers.PaymentRank
public import Myers.PaymentTables

@[expose] public section

/-!
Executable checker. Each point's baseline includes the
credit f(m), so the total compares to the target directly. This permits
natural numbers throughout. Rejected points are checked in all gaps.
-/
namespace Myers.Payment
open Word (rank credit target)

def baseline (f : ℕ → ℕ) (u : Profile → ℕ) (v : Profile) : ℕ :=
  f v.m - min (u v) (f v.m - f (v.m+1))

def net (f : ℕ → ℕ) (u : Profile → ℕ) (v : Profile) : Table → ℕ
  | [] => baseline f u v
  | (w,z) :: rest =>
    let t := net f u v rest
    if Compatible v w then max t (z + f w.m - u w) else t

/-- The score bounds the cost of the true profile, charged or uncharged. -/
theorem net_bound (f : ℕ → ℕ) (hf : Antitone f) (u : Profile → ℕ) (v w : Profile)
    (h : Compatible v w) (z : ℕ) (opts : Table)
    (hz : z = 0 ∨ Covered opts (w,z)) :
    z + f w.m ≤ net f u v opts + u w := by
  induction opts with
  | nil =>
    rcases hz with rfl | ⟨_,hm,_⟩
    · have he : v.m ≤ w.m := Nat.add_le_add h.1 h.2.1
      rw [net, baseline]
      rcases he.eq_or_lt with hm | hm
      · rw [h.eq_of_m hm]
        omega
      · have ht := hf (show v.m+1 ≤ w.m from hm)
        have hh : f (v.m+1) ≤ f v.m := hf (Nat.le_succ v.m)
        omega
    · simp at hm
  | cons e es ih =>
    obtain ⟨p,c⟩ := e
    have hl : net f u v es ≤ net f u v ((p,c)::es) := by
      rw [net]; dsimp only; split <;> omega
    by_cases hs : z = 0 ∨ Covered es (w,z)
    · exact (ih hs).trans (Nat.add_le_add_right hl _)
    rcases hz with hz | ⟨c',hm,hc⟩
    · exact (hs (.inl hz)).elim
    rcases List.mem_cons.mp hm with he | he
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      change z ≤ c' at hc
      simp only [net, h, ↓reduceIte]
      omega
    · exact (hs (.inr ⟨c',he,hc⟩)).elim

variable {α : Type*} [LinearOrder α]

def scores (h : ℕ) (opts : Table) : List α → ℕ
  | [] => 0
  | x :: l => net (credit h (h+2)) (unit (h+2) x l) (profile x l) opts + scores h opts l

theorem mapped_scores (h : ℕ) (opts : Table) (w : List α) {l : List α} (hl : l ⊆ w) :
    scores h opts (l.map (rank w)) = scores h opts l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx : x ∈ w := hl (by simp)
    have ht : l ⊆ w := fun _ hy => hl (List.mem_cons_of_mem _ hy)
    have he : unit (h+2) (rank w x) (l.map (rank w)) = unit (h+2) x l :=
      funext (mapped_unit w ht hx _)
    rw [List.map_cons, scores, scores, ih ht, he, mapped_profile w ht x]

def large (M : ℕ) (opts : Table) := opts.filter fun e => decide (M < e.1.m)

def excludes (M : ℕ) (opts : Table) (q : List ℕ) : Bool :=
  let rows := large M opts
  rows.isEmpty || q.tails.all fun l => (List.range (q.length+1)).all fun x =>
    let v := profile x l
    decide (v.m ≤ M) || rows.all fun e => decide (¬Compatible v e.1)

theorem excludes_sound {M : ℕ} {opts : Table} (w : List α)
    (hc : excludes M opts (Word.norm w).reverse = true)
    (l : List α) (hl : l.IsSuffix w.reverse)
    (x : α) (hx : M < (profile x l).m) (p : Profile) (hp : Compatible (profile x l) p)
    (z : ℕ) (hz : Covered opts (p,z)) : False := by
  obtain ⟨c,hm,_⟩ := hz
  have hm' : (p,c) ∈ large M opts :=
    List.mem_filter.mpr ⟨hm, decide_eq_true (hx.trans_le (Nat.add_le_add hp.1 hp.2.1))⟩
  unfold excludes Word.norm at hc
  rw [← List.map_reverse] at hc
  dsimp only at hc
  rw [Bool.or_eq_true] at hc
  rcases hc with hem | hc
  · simp only [List.isEmpty_iff] at hem
    simp [hem] at hm'
  have ha := List.all_eq_true.mp hc (l.map (rank w)) ((List.mem_tails _ _).mpr (hl.map _))
  have hb := List.all_eq_true.mp ha (rank w x) (by
    simp only [List.mem_range, List.length_map, List.length_reverse]
    exact Nat.lt_succ_of_le List.countP_le_length)
  have hs : l ⊆ w := fun _ hy => List.mem_reverse.mp (hl.sublist.subset hy)
  simp only [mapped_profile w hs x, Bool.or_eq_true, decide_eq_true_eq, hx.not_ge, false_or] at hb
  exact (of_decide_eq_true (List.all_eq_true.mp hb _ hm')) hp

def terminal (h : ℕ) (q : List ℕ) : Bool :=
  excludes ((h+2).choose 2) (table h) q.reverse &&
    decide (scores h (table h) q.reverse ≤ target h (h+2))

theorem terminal_sound (h : ℕ) (w : List α) (hc : terminal h (Word.norm w) = true) :
    scores h (table h) w.reverse ≤ target h (h+2) ∧
    ∀ l : List α, l.IsSuffix w.reverse → ∀ x : α, (h+2).choose 2 < (profile x l).m →
      ∀ p, Compatible (profile x l) p → ∀ z, Covered (table h) (p,z) → False := by
  rw [terminal, Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨?_,excludes_sound w hc.1⟩
  have hs : w.reverse ⊆ w := fun _ hy => List.mem_reverse.mp hy
  simpa only [Word.norm, ← List.map_reverse, mapped_scores h _ w hs] using hc.2

end Myers.Payment

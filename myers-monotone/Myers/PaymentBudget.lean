module

public import Myers.WordSearch

@[expose] public section

/-! A charge list carries only candidate upper bounds. This
file verifies the separate assertion that all sequences from the list
obeying (9.2) have total charge at most B. -/
namespace Myers.Payment

structure Profile where
  a : ℕ
  b : ℕ
  r : ℕ
  s : ℕ
deriving DecidableEq, Repr

def Profile.m (p : Profile) := p.a + p.b
abbrev Entry := Profile × ℕ
abbrev Table := List Entry

def after (p q : Profile) : Prop := p.r+p.a ≤ q.r ∨ p.s+p.b ≤ q.s
instance (p q : Profile) : Decidable (after p q) := by unfold after; infer_instance

/-- The true sequence can use a smaller charge than the row's cap. -/
def Covered (opts : Table) (v : Entry) :=
  ∃ c, (v.1,c) ∈ opts ∧ v.2 ≤ c

def budgetCheck : ℕ → ℕ → Table → Bool
  | 0, _, opts => opts.isEmpty
  | d+1, B, opts => opts.all fun v =>
    decide (v.2 ≤ B) &&
      budgetCheck d (B-v.2) (opts.filter fun w => decide (after v.1 w.1))

theorem budgetCheck_sound {d B opts} (hc : budgetCheck d B opts = true)
    (l : List Entry) (hl : ∀ v ∈ l, Covered opts v)
    (hp : l.Pairwise (fun v w => after v.1 w.1)) : (l.map Prod.snd).sum ≤ B := by
  induction d generalizing B opts l with
  | zero =>
    cases l with
    | nil => simp
    | cons v l =>
      obtain ⟨c,hc',_⟩ := hl v (by simp)
      simp [budgetCheck] at hc
      simp [hc] at hc'
  | succ d ih =>
    cases l with
    | nil => simp
    | cons v l =>
      obtain ⟨c,hc',hvc⟩ := hl v (by simp)
      obtain ⟨ha,hp'⟩ := List.pairwise_cons.mp hp
      rw [budgetCheck, List.all_eq_true] at hc
      have hv := hc _ hc'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have ht := ih hv.2 l (by
        intro w hw
        obtain ⟨c',hm,he⟩ := hl w (by simp [hw])
        exact ⟨c', List.mem_filter.mpr ⟨hm, decide_eq_true (ha w hw)⟩, he⟩) hp'
      simp only [List.map_cons, List.sum_cons]
      omega

/-- The four directional charges cover any negative total. -/
def charge (e e₁ : ℤ) : ℕ := min (-e).toNat (-e₁).toNat

theorem cover_total (a b c d : ℤ) :
    let e := a+b+c+d
    (-e).toNat ≤ charge e a + charge e b + charge e c + charge e d := by
  unfold charge
  omega

end Myers.Payment

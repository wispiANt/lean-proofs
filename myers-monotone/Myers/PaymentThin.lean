module

public import Myers.PaymentQuick

@[expose] public section

/-! Skip rows that cannot beat the baseline. This is an identity for
the entire scoring recurrence, including outside the threshold range. -/
namespace Myers.Payment
noncomputable section

def useful (f : ℕ → ℕ) (m : ℕ) (e : Entry) :=
  Nat.ble m e.1.m && Nat.ble (f m) (Nat.add e.2 (f e.1.m))

theorem base_le (f : ℕ → ℕ) (u : Profile → ℕ) (v : Profile) (l : Table) :
    baseline f u v ≤ net f u v l := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    obtain ⟨w,z⟩ := e
    rw [net]; dsimp only; split <;> omega

theorem thin_net (f : ℕ → ℕ) (u : Profile → ℕ) (v : Profile) (hu : u v ≤ 1) (l : Table) :
    net f u v l = net f u v (l.filter (useful f v.m)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨w,z⟩ := e
    cases he : useful f v.m (w,z) with
    | true => simp only [List.filter_cons_of_pos he, net, ih]
    | false =>
      rw [List.filter_cons_of_neg (by simp [he]), net, ← ih]
      dsimp only
      split
      · rename_i hc
        have hm : v.m ≤ w.m := Nat.add_le_add hc.1 hc.2.1
        have hlt : z + f w.m < f v.m := by
          by_contra! h
          have hh : useful f v.m (w,z) = true := by simp [useful, hm, h]
          simp [he] at hh
        have hb := base_le f u v l
        unfold baseline at hb
        exact max_eq_left (by omega)
      · rfl

def shortlist (f : ℕ → ℕ) (M : ℕ) (l : Table) (m : ℕ) :=
  ((List.range (M+1)).map (fun t => l.filter (useful f t))).getD m l

theorem net_short (f : ℕ → ℕ) (u : Profile → ℕ) (v : Profile) (hu : u v ≤ 1)
    (M : ℕ) (l : Table) :
    net f u v l = quickNet f u v (shortlist f M l v.m) := by
  rw [← net_eq, shortlist, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : v.m < M+1
  · rw [List.getElem?_range h]
    exact thin_net f u v hu l
  · rw [List.getElem?_eq_none (by simpa using not_lt.mp h)]
    rfl

def thinScores (h : ℕ) (l : List ℕ) : ℕ :=
  @List.rec _ (fun _ => ℕ) 0 (fun x a t =>
    let v := profile x a
    let f := Word.credit h (h+2)
    Nat.add (quickNet f (unit (h+2) x a) v (shortlist f ((h+2).choose 2) (table h) v.m)) t) l

theorem thin_eq (h : ℕ) (l : List ℕ) : scores h (table h) l = thinScores h l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [scores, net_short _ _ _ (by unfold unit; split <;> omega) ((h+2).choose 2), ih]
    rfl

theorem terminal_thin (h : ℕ) : terminal h = fun q =>
    excludes ((h+2).choose 2) (table h) q.reverse &&
      Nat.ble (thinScores h q.reverse) (Word.target h (h+2)) := by
  funext q
  apply Bool.eq_iff_iff.mpr
  simp [terminal, thin_eq]

end
end Myers.Payment

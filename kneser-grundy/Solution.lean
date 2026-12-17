module

public import KneserGrundy

public section
namespace KneserGrundy

theorem small_divisor {m r : ℕ} (hr : 2 ≤ r) (hs : r ≤ 3) (hm : r ≤ m) :
    ∃ p a : ℕ, p.Prime ∧ r ≤ p^a ∧ p^a ∣ m := by
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  by_cases h : r ≤ p
  · exact ⟨p,1,hp,by simpa,by simpa⟩
  have := hp.two_le
  have he : p = 2 := by omega
  subst p
  obtain ⟨d,hd⟩ := hpm
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  by_cases h' : r ≤ q
  · exact ⟨q,1,hq,by simpa,by simpa [hd] using dvd_mul_of_dvd_right hqd 2⟩
  have := hq.two_le
  have he : q = 2 := by omega
  subst q
  exact ⟨2,2,hp,by omega,by rw [hd,pow_two]; exact Nat.mul_dvd_mul_left _ hqd⟩

theorem covered (n r : ℕ) (hr : 2 ≤ r) (hn : 3 * r ≤ n)
    (hcase : r ≤ 3 ∨ 4*r+2 ≤ n ∨ ∃ p a : ℕ, p.Prime ∧ r ≤ p^a ∧ p^a ∣ n-2*r) :
    IsGreatest {k : ℕ | ∃ p : Fin k → Vertex n r, Legal (graph n r) p}
      ((n - 1).choose (r - 1)) ∧
    (∃ p : Fin ((n - 1).choose (r - 1)) → Vertex n r,
      Legal (graph n r) p ∧ Dominates (graph n r) p) ∧
    grundy (graph n r) = (n - 1).choose (r - 1) := by
  by_cases hl : 4 ≤ r ∧ 4*r+2 ≤ n
  · exact large n r hl.1 hl.2
  have hpp : ∃ p a : ℕ, p.Prime ∧ r ≤ p^a ∧ p^a ∣ n-2*r := by
    rcases hcase with h|h|h
    · exact small_divisor hr h (by omega)
    · exact small_divisor hr (by omega) (by omega)
    · exact h
  obtain ⟨p,a,hp,ha,hd⟩ := hpp
  let : Fact p.Prime := ⟨hp⟩
  have att := star n r (by omega) (by omega)
  have h := bridge att (fun q hq => by
    obtain ⟨P⟩ := pairs_of_legal hq
    exact Rank.upper P hr (by omega) ha hd)
  exact ⟨h.1,att,h.2⟩

theorem kneser_grundy (n r : ℕ) (hr : 2 ≤ r) (hn : 3 * r ≤ n) :
    IsGreatest {k : ℕ | ∃ p : Fin k → Vertex n r, Legal (graph n r) p}
      ((n - 1).choose (r - 1)) ∧
    (∃ p : Fin ((n - 1).choose (r - 1)) → Vertex n r,
      Legal (graph n r) p ∧ Dominates (graph n r) p) ∧
    grundy (graph n r) = (n - 1).choose (r - 1) := by
  by_cases hs : r ≤ 3
  · exact covered n r hr hn (.inl hs)
  by_cases hl : 4*r+2 ≤ n
  · exact large n r (by omega) hl
  have hlex := lex_bound hn
  have hupper : ∀ {m}, Pairs n r m → m ≤ (n-1).choose (r-1) := by
    intro m P
    by_cases h : r < 64
    · rcases Finite.grid (by omega) h hn (by omega) with hb|⟨p,a,hp,ha,hd⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact P.upper_balanced hr hn hlex hb
      · let : Fact p.Prime := ⟨hp⟩
        exact Rank.upper P hr (by omega) ha hd
      · exact P.upper16 hlex
      · exact P.upper18 hlex (fun _ _ hL hR hT => lex_common (n := 18) (r := 6)
          (t := 12) (by decide) (by decide) hL hR hT)
    exact P.upper_balanced hr hn hlex (Finite.strip (by omega) hn (by omega))
  have att := star n r (by omega) (by omega)
  have h := bridge att (fun _ hp => (pairs_of_legal hp).elim hupper)
  exact ⟨h.1,att,h.2⟩

end KneserGrundy

module

public import EK.Poly4Real

@[expose] public section


namespace EK.Large
open EK.Finite EK.Finite.Box

/-- The two possible values for m, the two variance endpoints and both
endpoints of the third-moment correction give exactly eight tests. -/
theorem as_corners (k : ℕ) (v : Row) (a b t : ℝ)
    (hp : ∀ x ∈ [0, (1/4 : ℚ)], ∀ m w : Bool, 0 < eval v (atRank k x v) m w a b t) :
    corners k (515/1000) v a b t := by
  intro m hm y hy x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm hy
  rcases hm with rfl|rfl <;> rcases hy with rfl|rfl
  · exact hp x hx false false
  · exact hp x hx false true
  · exact hp x hx true false
  · exact hp x hx true true

theorem parameterize {v : Row} {a b t a₀ : ℝ}
    (hl : (v.lo : ℝ) ≤ b) (hu : b ≤ v.hi)
    (ht : 0 ≤ t) (ht' : t ≤ b)
    (ha : a₀+276/100*(b-t)+345/100*t ≤ a) (ha' : a ≤ 1/2+t) :
    ∃ X ∈ Set.Icc (0:ℝ) 1, ∃ Y ∈ Set.Icc (0:ℝ) 1, ∃ Z ∈ Set.Icc (0:ℝ) 1,
      (v.lo:ℝ)*(1-X)+v.hi*X = b ∧ b*Y = t ∧
      (a₀+b*(276/100)+t*(69/100))*(1-Z)+(1/2+t)*Z = a := by
  have segment {l u q : ℝ} (hl : l ≤ q) (hu : q ≤ u) :
      ∃ x ∈ Set.Icc (0:ℝ) 1, l*(1-x)+u*x = q := by
    rcases (hl.trans hu).eq_or_lt with h|h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
    have hd := sub_pos.mpr h
    refine ⟨(q-l)/(u-l), ⟨div_nonneg (sub_nonneg.mpr hl) hd.le,
      (div_le_one hd).mpr (by linarith)⟩, ?_⟩
    field_simp
    ring
  obtain ⟨X,hx,ex⟩ := segment hl hu
  obtain ⟨Y,hy,ey⟩ := segment ht ht'
  obtain ⟨Z,hz,ez⟩ := segment (by linarith : a₀+b*(276/100)+t*(69/100) ≤ a) ha'
  exact ⟨X,hx,Y,hy,Z,hz,ex,by simpa using ey,ez⟩

end EK.Large

module

public import LowCertificate

@[expose] public section

namespace AllColours.Bounded

/-- Split a finite check without retaining the kernel reduction of the
whole table in memory. -/
theorem check_parts (f : ℕ → Bool) (i m n : ℕ)
    (a : (List.range m).all (fun j => f (i+j)))
    (b : (List.range n).all (fun j => f (i+m+j))) :
    (List.range (m+n)).all (fun j => f (i+j)) := by
  simp only [List.all_eq_true,List.mem_range] at *
  intro j h
  by_cases hj : j < m
  · exact a j hj
  rw [show i+j = i+m+(j-m) by omega]
  exact b _ (by omega)

theorem check_all (f : ℕ → Bool) (n : ℕ)
    (a : (List.range n).all (fun j => f (0+j))) :
    (List.range n).all f := by simpa using a

end AllColours.Bounded

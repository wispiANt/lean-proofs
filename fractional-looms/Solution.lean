module
public import FractionalLooms

public section
namespace Loom

theorem eight : ExampleOf 65 8 15 (15 / 2) :=
  ⟨Cell,inferInstance,inferInstance,A,B,order,base⟩

theorem powers (t : ℕ) (ht : 0 < t) :
    ExampleOf (65 ^ t) (8 ^ t) (2 * 8 ^ t - 1) ((15 / 2) ^ t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl|h
    · simpa using eight
    obtain ⟨V,inst,dec,F,H,hv,hr⟩ := ih h
    rw [pow_succ,pow_succ,pow_succ]
    refine ⟨V × Cell,inferInstance,inferInstance,_,_,?_,multiply hr base⟩
    rw [Fintype.card_prod,hv,order]
end Loom

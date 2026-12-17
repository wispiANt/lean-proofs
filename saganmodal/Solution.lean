module
public import Sagan.Hall
public import Sagan.Mode
public import Sagan.Layers
public section
namespace Sagan

theorem modal (c : List ℕ) (hc : Positive c) : Modal c := by
  obtain ⟨m,hu,hd⟩ := mode c hc
  apply concatenate c m
  · exact fun n hn => (Sagan.matches c n (flow c hc n)).1 (hu n (by omega))
  · exact fun n hn => (Sagan.matches c n (flow c hc n)).2 (hd n (by omega))

theorem rectangle (k l : ℕ) (_hk : 0 < k) (hl : 0 < l) :
    Modal (List.replicate k l) := by
  apply modal
  intro i hi
  exact (List.eq_of_mem_replicate hi).symm ▸ hl

end Sagan

module
public import Multipartite.Coverage
public import Multipartite.Data41
public import Multipartite.Data42
public import Multipartite.Data43
@[expose] public section
namespace Gap.Four.Fast
theorem complete41 : Complete 4 1 := by
  intro F h
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨_,pass41_0⟩
  · exact ⟨_,pass41_1⟩
  · exact ⟨_,pass41_2⟩
  · exact ⟨_,pass41_3⟩
theorem complete42 : Complete 4 2 := by
  intro F h
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,pass42_0⟩
  · exact ⟨_,pass42_1⟩
  · exact ⟨_,pass42_2⟩
  · exact ⟨_,pass42_3⟩
  · exact ⟨_,pass42_4⟩
  · exact ⟨_,pass42_5⟩
  · exact ⟨_,pass42_6⟩
  · exact ⟨_,pass42_7⟩
  · exact ⟨_,pass42_8⟩
  · exact ⟨_,pass42_9⟩
  · exact ⟨_,pass42_10⟩
  · exact ⟨_,pass42_11⟩
theorem complete43 : Complete 4 3 := by
  intro F h
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨_,pass43_0⟩
  · exact ⟨_,pass43_1⟩
  · exact ⟨_,pass43_2⟩
theorem upper4 (G : Graph 4 4) : G.cost ≤ 4 := by
  apply four _ G
  apply full_four
  intro l lo hi
  have : l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact complete41
  · exact complete42
  · exact complete43
end Gap.Four.Fast

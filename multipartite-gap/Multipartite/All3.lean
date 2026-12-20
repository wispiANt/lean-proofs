module
public import Multipartite.Coverage
public import Multipartite.Data31
public import Multipartite.Data32
@[expose] public section
namespace Gap.Four.Fast
theorem complete31 : Complete 3 1 := by
  intro F h
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨_,pass31_0⟩
  · exact ⟨_,pass31_1⟩
  · exact ⟨_,pass31_2⟩
  · exact ⟨_,pass31_3⟩
theorem complete32 : Complete 3 2 := by
  intro F h
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,pass32_0⟩
  · exact ⟨_,pass32_1⟩
  · exact ⟨_,pass32_2⟩
  · exact ⟨_,pass32_3⟩
  · exact ⟨_,pass32_4⟩
  · exact ⟨_,pass32_5⟩
  · exact ⟨_,pass32_6⟩
  · exact ⟨_,pass32_7⟩
  · exact ⟨_,pass32_8⟩
  · exact ⟨_,pass32_9⟩
  · exact ⟨_,pass32_10⟩
  · exact ⟨_,pass32_11⟩
theorem upper3 (G : Graph 3 4) : G.cost ≤ 5 := by
  apply three _ G
  apply full_three
  intro l lo hi
  have : l = 1 ∨ l = 2 := by omega
  rcases this with rfl | rfl
  · exact complete31
  · exact complete32
end Gap.Four.Fast

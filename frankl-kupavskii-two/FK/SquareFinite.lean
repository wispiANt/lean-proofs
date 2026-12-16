module

public import FK.SquareRows
public import FK.SquareCheck
public import FK.SquareDensities

@[expose] public section

namespace FK.Cert

set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
open EMC.Cert.Poly

/-- All inputs in the finite range are constants, so evaluation at zero
suffices. The certificates use exact rational arithmetic throughout. -/
private theorem of_verify {r : Check.Row} {k a M l u : E}
    (hv : Check.verify r k a M (Check.cut k a l) (Check.cut k a u)) :
    ∃ p, Signs p (k.val 0) (a.val 0) (M.val 0) (cut (k.val 0) (a.val 0) (l.val 0))
      (cut (k.val 0) (a.val 0) (u.val 0)) :=
  ⟨_, Check.verify_sound (le_refl 0) hv⟩

private theorem test7_0 :
    ∃ p, Signs p 7 (density 7) (460/1000) (cut 7 (density 7) 0) (cut 7 (density 7) 40) := by
  rw [density7]
  exact of_verify (r := ⟨19612/100000,9014/100000,34539/100000,-11034/100000,239816/100000,26246/100000,-56511/100000⟩) (k := 7) (a := 91310/170544)
    (M := 460/1000) (l := 0) (u := 40) (by decide +kernel)

private theorem test7_40 :
    ∃ p, Signs p 7 (density 7) (370/1000) (cut 7 (density 7) 40) (cut 7 (density 7) 60) := by
  rw [density7]
  exact of_verify (r := ⟨22725/100000,7890/100000,34132/100000,-6197/100000,240516/100000,32164/100000,-46651/100000⟩) (k := 7) (a := 91310/170544)
    (M := 370/1000) (l := 40) (u := 60) (by decide +kernel)

private theorem test7_60 :
    ∃ p, Signs p 7 (density 7) (350/1000) (cut 7 (density 7) 60) (cut 7 (density 7) 70) := by
  rw [density7]
  exact of_verify (r := ⟨24323/100000,7487/100000,34186/100000,-3927/100000,239863/100000,35329/100000,-42252/100000⟩) (k := 7) (a := 91310/170544)
    (M := 350/1000) (l := 60) (u := 70) (by decide +kernel)

private theorem test7_70 :
    ∃ p, Signs p 7 (density 7) (335/1000) (cut 7 (density 7) 70) (cut 7 (density 7) 75) := by
  rw [density7]
  exact of_verify (r := ⟨25155/100000,7290/100000,34242/100000,-2736/100000,239420/100000,37091/100000,-39890/100000⟩) (k := 7) (a := 91310/170544)
    (M := 335/1000) (l := 70) (u := 75) (by decide +kernel)

private theorem test7_75 :
    ∃ p, Signs p 7 (density 7) (320/1000) (cut 7 (density 7) 75) (cut 7 (density 7) 80) := by
  rw [density7]
  exact of_verify (r := ⟨26018/100000,7089/100000,34309/100000,-1479/100000,238905/100000,39018/100000,-37329/100000⟩) (k := 7) (a := 91310/170544)
    (M := 320/1000) (l := 75) (u := 80) (by decide +kernel)

private theorem test7_80 :
    ∃ p, Signs p 7 (density 7) (310/1000) (cut 7 (density 7) 80) (cut 7 (density 7) 85) := by
  rw [density7]
  exact of_verify (r := ⟨26922/100000,6877/100000,34378/100000,-134/100000,238311/100000,41148/100000,-34488/100000⟩) (k := 7) (a := 91310/170544)
    (M := 310/1000) (l := 80) (u := 85) (by decide +kernel)

private theorem test7_85 :
    ∃ p, Signs p 7 (density 7) (295/1000) (cut 7 (density 7) 85) (cut 7 (density 7) 100) := by
  rw [density7]
  exact of_verify (r := ⟨30030/100000,6119/100000,34458/100000,4707/100000,235880/100000,49266/100000,-23185/100000⟩) (k := 7) (a := 91310/170544)
    (M := 295/1000) (l := 85) (u := 100) (by decide +kernel)

private theorem test8_0 :
    ∃ p, Signs p 8 (density 8) (510/1000) (cut 8 (density 8) 0) (cut 8 (density 8) 50) := by
  rw [density8]
  exact of_verify (r := ⟨20486/100000,8368/100000,34475/100000,-9101/100000,244120/100000,29591/100000,-51921/100000⟩) (k := 8) (a := 584828/1081575)
    (M := 510/1000) (l := 0) (u := 50) (by decide +kernel)

private theorem test8_50 :
    ∃ p, Signs p 8 (density 8) (395/1000) (cut 8 (density 8) 50) (cut 8 (density 8) 100) := by
  rw [density8]
  exact of_verify (r := ⟨31140/100000,5587/100000,33793/100000,6410/100000,244236/100000,52836/100000,-18793/100000⟩) (k := 8) (a := 584828/1081575)
    (M := 395/1000) (l := 50) (u := 100) (by decide +kernel)

private theorem test9_0 :
    ∃ p, Signs p 9 (density 9) (460/1000) (cut 9 (density 9) 0) (cut 9 (density 9) 50) := by
  rw [density9]
  exact of_verify (r := ⟨31533/100000,5340/100000,33352/100000,7022/100000,249047/100000,53991/100000,-16931/100000⟩) (k := 9) (a := 3758042/6906900)
    (M := 460/1000) (l := 0) (u := 50) (by decide +kernel)

private theorem test9_50 :
    ∃ p, Signs p 9 (density 9) (460/1000) (cut 9 (density 9) 50) (cut 9 (density 9) 100) := by
  rw [density9]
  exact of_verify (r := ⟨31533/100000,5340/100000,33352/100000,7022/100000,249047/100000,53991/100000,-16931/100000⟩) (k := 9) (a := 3758042/6906900)
    (M := 460/1000) (l := 50) (u := 100) (by decide +kernel)

private theorem test10_0 :
    ∃ p, Signs p 10 (density 10) (495/1000) (cut 10 (density 10) 0) (cut 10 (density 10) 50) := by
  rw [density10]
  exact of_verify (r := ⟨31350/100000,5281/100000,33149/100000,6866/100000,251236/100000,53633/100000,-16834/100000⟩) (k := 10) (a := 24229779/44352165)
    (M := 495/1000) (l := 0) (u := 50) (by decide +kernel)

private theorem test10_50 :
    ∃ p, Signs p 10 (density 10) (495/1000) (cut 10 (density 10) 50) (cut 10 (density 10) 100) := by
  rw [density10]
  exact of_verify (r := ⟨31350/100000,5281/100000,33149/100000,6866/100000,251236/100000,53633/100000,-16834/100000⟩) (k := 10) (a := 24229779/44352165)
    (M := 495/1000) (l := 50) (u := 100) (by decide +kernel)

private theorem test11_0 :
    ∃ p, Signs p 11 (density 11) (495/1000) (cut 11 (density 11) 0) (cut 11 (density 11) 50) := by
  rw [density11]
  exact of_verify (r := ⟨31350/100000,5281/100000,33149/100000,6866/100000,251236/100000,53633/100000,-16834/100000⟩) (k := 11) (a := 156720566/286097760)
    (M := 495/1000) (l := 0) (u := 50) (by decide +kernel)

private theorem test11_50 :
    ∃ p, Signs p 11 (density 11) (495/1000) (cut 11 (density 11) 50) (cut 11 (density 11) 100) := by
  rw [density11]
  exact of_verify (r := ⟨31350/100000,5281/100000,33149/100000,6866/100000,251236/100000,53633/100000,-16834/100000⟩) (k := 11) (a := 156720566/286097760)
    (M := 495/1000) (l := 50) (u := 100) (by decide +kernel)

private theorem test12_0 :
    ∃ p, Signs p 12 (density 12) (495/1000) (cut 12 (density 12) 0) (cut 12 (density 12) 50) := by
  rw [density12]
  exact of_verify (r := ⟨31350/100000,5281/100000,33149/100000,6866/100000,251236/100000,53633/100000,-16834/100000⟩) (k := 12) (a := 1016679120/1852482996)
    (M := 495/1000) (l := 0) (u := 50) (by decide +kernel)

private theorem test12_50 :
    ∃ p, Signs p 12 (density 12) (495/1000) (cut 12 (density 12) 50) (cut 12 (density 12) 100) := by
  rw [density12]
  exact of_verify (r := ⟨31350/100000,5281/100000,33149/100000,6866/100000,251236/100000,53633/100000,-16834/100000⟩) (k := 12) (a := 1016679120/1852482996)
    (M := 495/1000) (l := 50) (u := 100) (by decide +kernel)

private theorem test13_0 :
    ∃ p, Signs p 13 (density 13) (520/1000) (cut 13 (density 13) 0) (cut 13 (density 13) 50) := by
  rw [density13]
  exact of_verify (r := ⟨29417/100000,5444/100000,33037/100000,5194/100000,247392/100000,49616/100000,-17124/100000⟩) (k := 13) (a := 6613072286/12033222880)
    (M := 520/1000) (l := 0) (u := 50) (by decide +kernel)

private theorem test13_50 :
    ∃ p, Signs p 13 (density 13) (520/1000) (cut 13 (density 13) 50) (cut 13 (density 13) 100) := by
  rw [density13]
  exact of_verify (r := ⟨29417/100000,5444/100000,33037/100000,5194/100000,247392/100000,49616/100000,-17124/100000⟩) (k := 13) (a := 6613072286/12033222880)
    (M := 520/1000) (l := 50) (u := 100) (by decide +kernel)

private theorem test14_0 :
    ∃ p, Signs p 14 (density 14) (520/1000) (cut 14 (density 14) 0) (cut 14 (density 14) 50) := by
  rw [density14]
  exact of_verify (r := ⟨29417/100000,5444/100000,33037/100000,5194/100000,247392/100000,49616/100000,-17124/100000⟩) (k := 14) (a := 43118749342/78378960360)
    (M := 520/1000) (l := 0) (u := 50) (by decide +kernel)

private theorem test14_50 :
    ∃ p, Signs p 14 (density 14) (520/1000) (cut 14 (density 14) 50) (cut 14 (density 14) 100) := by
  rw [density14]
  exact of_verify (r := ⟨29417/100000,5444/100000,33037/100000,5194/100000,247392/100000,49616/100000,-17124/100000⟩) (k := 14) (a := 43118749342/78378960360)
    (M := 520/1000) (l := 50) (u := 100) (by decide +kernel)

private theorem test15_0 :
    ∃ p, Signs p 15 (density 15) (520/1000) (cut 15 (density 15) 0) (cut 15 (density 15) 50) := by
  rw [density15]
  exact of_verify (r := ⟨29417/100000,5444/100000,33037/100000,5194/100000,247392/100000,49616/100000,-17124/100000⟩) (k := 15) (a := 281749584730/511738760544)
    (M := 520/1000) (l := 0) (u := 50) (by decide +kernel)

private theorem test15_50 :
    ∃ p, Signs p 15 (density 15) (520/1000) (cut 15 (density 15) 50) (cut 15 (density 15) 100) := by
  rw [density15]
  exact of_verify (r := ⟨29417/100000,5444/100000,33037/100000,5194/100000,247392/100000,49616/100000,-17124/100000⟩) (k := 15) (a := 281749584730/511738760544)
    (M := 520/1000) (l := 50) (u := 100) (by decide +kernel)

private theorem test16_0 :
    ∃ p, Signs p 16 (density 16) (520/1000) (cut 16 (density 16) 0) (cut 16 (density 16) 50) := by
  rw [density16]
  exact of_verify (r := ⟨29417/100000,5444/100000,33037/100000,5194/100000,247392/100000,49616/100000,-17124/100000⟩) (k := 16) (a := 1844575843700/3348108992991)
    (M := 520/1000) (l := 0) (u := 50) (by decide +kernel)

private theorem test16_50 :
    ∃ p, Signs p 16 (density 16) (520/1000) (cut 16 (density 16) 50) (cut 16 (density 16) 100) := by
  rw [density16]
  exact of_verify (r := ⟨29417/100000,5444/100000,33037/100000,5194/100000,247392/100000,49616/100000,-17124/100000⟩) (k := 16) (a := 1844575843700/3348108992991)
    (M := 520/1000) (l := 50) (u := 100) (by decide +kernel)

private theorem test17_0 :
    ∃ p, Signs p 17 (density 17) (520/1000) (cut 17 (density 17) 0) (cut 17 (density 17) 50) := by
  rw [density17]
  exact of_verify (r := ⟨29417/100000,5444/100000,33037/100000,5194/100000,247392/100000,49616/100000,-17124/100000⟩) (k := 17) (a := 12097042163162/21945588357420)
    (M := 520/1000) (l := 0) (u := 50) (by decide +kernel)

private theorem test17_50 :
    ∃ p, Signs p 17 (density 17) (520/1000) (cut 17 (density 17) 50) (cut 17 (density 17) 100) := by
  rw [density17]
  exact of_verify (r := ⟨29417/100000,5444/100000,33037/100000,5194/100000,247392/100000,49616/100000,-17124/100000⟩) (k := 17) (a := 12097042163162/21945588357420)
    (M := 520/1000) (l := 50) (u := 100) (by decide +kernel)

private theorem test18_0 :
    ∃ p, Signs p 18 (density 18) (520/1000) (cut 18 (density 18) 0) (cut 18 (density 18) 50) := by
  rw [density18]
  exact of_verify (r := ⟨29417/100000,5444/100000,33037/100000,5194/100000,247392/100000,49616/100000,-17124/100000⟩) (k := 18) (a := 79457604059857/144079707346575)
    (M := 520/1000) (l := 0) (u := 50) (by decide +kernel)

private theorem test18_50 :
    ∃ p, Signs p 18 (density 18) (520/1000) (cut 18 (density 18) 50) (cut 18 (density 18) 100) := by
  rw [density18]
  exact of_verify (r := ⟨29417/100000,5444/100000,33037/100000,5194/100000,247392/100000,49616/100000,-17124/100000⟩) (k := 18) (a := 79457604059857/144079707346575)
    (M := 520/1000) (l := 50) (u := 100) (by decide +kernel)

private theorem test19_0 :
    ∃ p, Signs p 19 (density 19) (520/1000) (cut 19 (density 19) 0) (cut 19 (density 19) 50) := by
  rw [density19]
  exact of_verify (r := ⟨29417/100000,5444/100000,33037/100000,5194/100000,247392/100000,49616/100000,-17124/100000⟩) (k := 19) (a := 522635840657702/947309492837400)
    (M := 520/1000) (l := 0) (u := 50) (by decide +kernel)

private theorem test19_50 :
    ∃ p, Signs p 19 (density 19) (520/1000) (cut 19 (density 19) 50) (cut 19 (density 19) 100) := by
  rw [density19]
  exact of_verify (r := ⟨29417/100000,5444/100000,33037/100000,5194/100000,247392/100000,49616/100000,-17124/100000⟩) (k := 19) (a := 522635840657702/947309492837400)
    (M := 520/1000) (l := 50) (u := 100) (by decide +kernel)


theorem smallSigns {k : ℕ} {l r M : ℝ} (hr : row k l r M) :
    ∃ p, Signs p k (density k) M (cut k (density k) l) (cut k (density k) r) := by
  rcases hr with ⟨rfl,h⟩|⟨rfl,h⟩|⟨h,hk⟩
  · rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp only [Nat.cast_ofNat]
    · exact test7_0
    · exact test7_40
    · exact test7_60
    · exact test7_70
    · exact test7_75
    · exact test7_80
    · exact test7_85
  · rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp only [Nat.cast_ofNat]
    · exact test8_0
    · exact test8_50
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rcases hk with ⟨rfl,rfl⟩|⟨hl,hu,rfl⟩|⟨hl,hu,rfl⟩
      · simp only [Nat.cast_ofNat]; exact test9_0
      · have h : k = 10 ∨ k = 11 ∨ k = 12 := by omega
        rcases h with rfl|rfl|rfl <;> simp only [Nat.cast_ofNat]
        · exact test10_0
        · exact test11_0
        · exact test12_0
      · have h : k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by omega
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Nat.cast_ofNat]
        · exact test13_0
        · exact test14_0
        · exact test15_0
        · exact test16_0
        · exact test17_0
        · exact test18_0
        · exact test19_0
    · rcases hk with ⟨rfl,rfl⟩|⟨hl,hu,rfl⟩|⟨hl,hu,rfl⟩
      · simp only [Nat.cast_ofNat]; exact test9_50
      · have h : k = 10 ∨ k = 11 ∨ k = 12 := by omega
        rcases h with rfl|rfl|rfl <;> simp only [Nat.cast_ofNat]
        · exact test10_50
        · exact test11_50
        · exact test12_50
      · have h : k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by omega
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Nat.cast_ofNat]
        · exact test13_50
        · exact test14_50
        · exact test15_50
        · exact test16_50
        · exact test17_50
        · exact test18_50
        · exact test19_50

theorem cover {k : ℕ} {a m : ℝ} (hk : 7 ≤ k) (hk' : k ≤ 19)
    (hl : mLo k a ≤ m) (hh : m ≤ mHi k a) :
    ∃ l r M, row k l r M ∧ cut k a l ≤ m ∧ m ≤ cut k a r := by
  have left : cut k a 0 ≤ m := by simpa [cut] using hl
  have right : m ≤ cut k a 100 := by unfold cut; linarith
  by_cases h7 : k = 7
  · rcases le_total m (cut k a 40) with h|h40
    · exact ⟨0,40,460/1000, Or.inl ⟨h7,Or.inl ⟨rfl,rfl,rfl⟩⟩, left, h⟩
    rcases le_total m (cut k a 60) with h|h60
    · exact ⟨40,60,370/1000, Or.inl ⟨h7,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩, h40, h⟩
    rcases le_total m (cut k a 70) with h|h70
    · exact ⟨60,70,350/1000, Or.inl ⟨h7,Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))⟩, h60, h⟩
    rcases le_total m (cut k a 75) with h|h75
    · exact ⟨70,75,335/1000, Or.inl ⟨h7,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))⟩, h70, h⟩
    rcases le_total m (cut k a 80) with h|h80
    · exact ⟨75,80,320/1000, Or.inl ⟨h7,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))⟩, h75, h⟩
    rcases le_total m (cut k a 85) with h|h85
    · exact ⟨80,85,310/1000, Or.inl ⟨h7,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))⟩, h80, h⟩
    exact ⟨85,100,295/1000, Or.inl ⟨h7,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl⟩))))))⟩, h85, right⟩

  by_cases h8 : k = 8
  · rcases le_total m (cut k a 50) with h|h
    · exact ⟨0,50,510/1000, Or.inr (Or.inl ⟨h8,Or.inl ⟨rfl,rfl,rfl⟩⟩),left,h⟩
    · exact ⟨50,100,395/1000, Or.inr (Or.inl ⟨h8,Or.inr ⟨rfl,rfl,rfl⟩⟩),h,right⟩
  obtain ⟨M,hM⟩ : ∃ M : ℝ, k = 9 ∧ M=460/1000 ∨ 10 ≤ k ∧ k ≤ 12 ∧ M=495/1000 ∨
      13 ≤ k ∧ k ≤ 19 ∧ M=520/1000 := by
    by_cases h : k = 9
    · exact ⟨_, Or.inl ⟨h,rfl⟩⟩
    by_cases hu : k ≤ 12
    · exact ⟨_, Or.inr (Or.inl ⟨by omega,hu,rfl⟩)⟩
    exact ⟨_, Or.inr (Or.inr ⟨by omega,hk',rfl⟩)⟩
  rcases le_total m (cut k a 50) with h|h
  · exact ⟨0,50,M,Or.inr (Or.inr ⟨Or.inl ⟨rfl,rfl⟩,hM⟩),left,h⟩
  exact ⟨50,100,M,Or.inr (Or.inr ⟨Or.inr ⟨rfl,rfl⟩,hM⟩),h,right⟩

end FK.Cert

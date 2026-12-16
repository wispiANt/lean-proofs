module

public import FK.Scalar
@[expose] public section
namespace FK.Cert

lemma density7 : density 7 = 91310/170544 := by
  unfold density hmSize
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 7 ≤ 22),
      Nat.choose_eq_factorial_div_factorial (by decide : 7 ≤ 20),
      Nat.choose_eq_factorial_div_factorial (by decide : 6 ≤ 13)]
  norm_num

lemma density8 : density 8 = 584828/1081575 := by
  unfold density hmSize
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 8 ≤ 25),
      Nat.choose_eq_factorial_div_factorial (by decide : 8 ≤ 23),
      Nat.choose_eq_factorial_div_factorial (by decide : 7 ≤ 15)]
  norm_num

lemma density9 : density 9 = 3758042/6906900 := by
  unfold density hmSize
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 9 ≤ 28),
      Nat.choose_eq_factorial_div_factorial (by decide : 9 ≤ 26),
      Nat.choose_eq_factorial_div_factorial (by decide : 8 ≤ 17)]
  norm_num

lemma density10 : density 10 = 24229779/44352165 := by
  unfold density hmSize
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 10 ≤ 31),
      Nat.choose_eq_factorial_div_factorial (by decide : 10 ≤ 29),
      Nat.choose_eq_factorial_div_factorial (by decide : 9 ≤ 19)]
  norm_num

lemma density11 : density 11 = 156720566/286097760 := by
  unfold density hmSize
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 11 ≤ 34),
      Nat.choose_eq_factorial_div_factorial (by decide : 11 ≤ 32),
      Nat.choose_eq_factorial_div_factorial (by decide : 10 ≤ 21)]
  norm_num

lemma density12 : density 12 = 1016679120/1852482996 := by
  unfold density hmSize
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 12 ≤ 37),
      Nat.choose_eq_factorial_div_factorial (by decide : 12 ≤ 35),
      Nat.choose_eq_factorial_div_factorial (by decide : 11 ≤ 23)]
  norm_num

lemma density13 : density 13 = 6613072286/12033222880 := by
  unfold density hmSize
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 13 ≤ 40),
      Nat.choose_eq_factorial_div_factorial (by decide : 13 ≤ 38),
      Nat.choose_eq_factorial_div_factorial (by decide : 12 ≤ 25)]
  norm_num

lemma density14 : density 14 = 43118749342/78378960360 := by
  unfold density hmSize
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 14 ≤ 43),
      Nat.choose_eq_factorial_div_factorial (by decide : 14 ≤ 41),
      Nat.choose_eq_factorial_div_factorial (by decide : 13 ≤ 27)]
  norm_num

lemma density15 : density 15 = 281749584730/511738760544 := by
  unfold density hmSize
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 15 ≤ 46),
      Nat.choose_eq_factorial_div_factorial (by decide : 15 ≤ 44),
      Nat.choose_eq_factorial_div_factorial (by decide : 14 ≤ 29)]
  norm_num

lemma density16 : density 16 = 1844575843700/3348108992991 := by
  unfold density hmSize
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 16 ≤ 49),
      Nat.choose_eq_factorial_div_factorial (by decide : 16 ≤ 47),
      Nat.choose_eq_factorial_div_factorial (by decide : 15 ≤ 31)]
  norm_num

lemma density17 : density 17 = 12097042163162/21945588357420 := by
  unfold density hmSize
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 17 ≤ 52),
      Nat.choose_eq_factorial_div_factorial (by decide : 17 ≤ 50),
      Nat.choose_eq_factorial_div_factorial (by decide : 16 ≤ 33)]
  norm_num

lemma density18 : density 18 = 79457604059857/144079707346575 := by
  unfold density hmSize
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 18 ≤ 55),
      Nat.choose_eq_factorial_div_factorial (by decide : 18 ≤ 53),
      Nat.choose_eq_factorial_div_factorial (by decide : 17 ≤ 35)]
  norm_num

lemma density19 : density 19 = 522635840657702/947309492837400 := by
  unfold density hmSize
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 19 ≤ 58),
      Nat.choose_eq_factorial_div_factorial (by decide : 19 ≤ 56),
      Nat.choose_eq_factorial_div_factorial (by decide : 18 ≤ 37)]
  norm_num

end FK.Cert

module

public import TreeSwitchZero.BatchScreen

@[expose] public section


/-! Generated with batch_generate.py. Every list of factors is
checked by evaluation, and every shortlisted shape is accounted for. -/
namespace TreeSwitchZero.Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def data8 : List (List (List ℤ)) :=
  [[[-1], [1], [0], [0], [3, 0, -6, 0]], [[-1], [1], [0], [0], [7, 0, -6, 0]]]

theorem screen8 : Screened 8 :=
  screen (data := data8) (valid_of_check (by decide +kernel)) (by decide +kernel)


def data10 : List (List (List ℤ)) :=
  [[[-1], [1], [0], [0], [0], [0], [-6, 0], [-2, 0]]]

theorem screen10 : Screened 10 :=
  screen (data := data10) (valid_of_check (by decide +kernel)) (by decide +kernel)


def data12 : List (List (List ℤ)) :=
  [[[-1], [1], [0], [0], [-1, -1], [-1, 1], [11, 0, -7, 0]], [[-1], [1], [0], [0], [-1, -1], [-1, 1], [4, 0, -7, 0]], [[-1], [1], [0], [0], [-1, -1], [-1, 1], [8, 0, -7, 0]], [[-1], [-1], [0], [0], [1], [1], [-1, -1], [-6, 0], [-1, 1]]]

theorem screen12 : Screened 12 :=
  screen (data := data12) (valid_of_check (by decide +kernel)) (by decide +kernel)


def data13 : List (List (List ℤ)) :=
  [[[-1], [0], [1], [-1, -1], [-2, 0], [-1, 1], [3, 0, -6, 0]]]

theorem screen13 : Screened 13 :=
  screen (data := data13) (valid_of_check (by decide +kernel)) (by decide +kernel)


def data14 : List (List (List ℤ)) :=
  [[[-1], [1], [0], [0], [0], [0], [-1, -1], [-1, 1], [12, 0, -9, 0]], [[-1], [1], [0], [0], [-1, -1], [-1, 1], [-4, 0, 17, 0, -9, 0]], [[-1], [1], [0], [0], [-1, -1], [-3, 0], [-1, 1], [3, 0, -6, 0]], [[0], [0], [-1], [-1], [-1], [1], [1], [1], [-1, -1], [-7, 0], [-1, 1]], [[-1], [-1], [0], [0], [1], [1], [-1, -1], [-1, 1], [11, 0, -8, 0]], [[-1], [1], [0], [0], [-1, -1], [-2, 0], [-1, 1], [8, 0, -7, 0]], [[-1], [1], [0], [0], [-1, -1], [-1, 1], [-8, 0, 21, 0, -9, 0]], [[-1], [1], [0], [0], [-1, -1], [-1, 1], [-11, 0, 22, 0, -9, 0]], [[-1], [-1], [0], [0], [1], [1], [-1, -1], [-5, 0], [-3, 0], [-1, 1]], [[-1], [1], [0], [0], [-1, -1], [-3, 0], [-1, 1], [7, 0, -6, 0]], [[-1], [1], [0], [0], [-1, -1], [-1, 1], [-13, 0, 23, 0, -9, 0]], [[-2], [-1], [1], [2], [0], [0], [0], [0], [-2, 0], [3, 0, -6, 0]], [[-2], [-1], [1], [2], [0], [0], [0], [0], [0], [0], [-6, 0], [-2, 0]], [[-2], [2], [-1], [-1], [0], [0], [1], [1], [-2, 0], [1, 0, -5, 0]], [[-1], [1], [0], [0], [-1, -1], [-1, 1], [3, -4, -1], [-3, -4, 1]]]

theorem screen14 : Screened 14 :=
  screen (data := data14) (valid_of_check (by decide +kernel)) (by decide +kernel)

end TreeSwitchZero.Enumeration

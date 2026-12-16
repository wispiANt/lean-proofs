module


@[expose] public section

namespace Six
abbrev Ix := Fin 16
abbrev ZMat := Ix → Ix → Int

def six {α : Type} (x0 x1 x2 x3 x4 x5 : α) (i : Fin 6) : α :=
  match i.val with
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4
  | _ => x5
def vec {α : Type} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : α) (i : Fin 16) : α :=
  match i.val with
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4
  | 5 => x5
  | 6 => x6
  | 7 => x7
  | 8 => x8
  | 9 => x9
  | 10 => x10
  | 11 => x11
  | 12 => x12
  | 13 => x13
  | 14 => x14
  | _ => x15

def diag (v : Ix → Int) : ZMat := fun i j => if i = j then v i else 0

def mul (A B : ZMat) : ZMat := fun i j =>
  A i 0 * B 0 j +
  A i 1 * B 1 j +
  A i 2 * B 2 j +
  A i 3 * B 3 j +
  A i 4 * B 4 j +
  A i 5 * B 5 j +
  A i 6 * B 6 j +
  A i 7 * B 7 j +
  A i 8 * B 8 j +
  A i 9 * B 9 j +
  A i 10 * B 10 j +
  A i 11 * B 11 j +
  A i 12 * B 12 j +
  A i 13 * B 13 j +
  A i 14 * B 14 j +
  A i 15 * B 15 j
end Six

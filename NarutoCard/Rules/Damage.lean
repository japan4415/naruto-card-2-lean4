module

public import Std

@[expose] public section

namespace NarutoCard

structure Offense where
  dmg : Nat
  power : Nat
  deriving DecidableEq, Repr

inductive TargetKind where
  | leader | character
  deriving DecidableEq, Repr

def damage (a : Offense) : TargetKind → Nat
  | .leader => a.dmg
  | .character => a.power

def Offense.boost (a : Offense) (n : Nat) : Offense :=
  { a with power := a.power + n }

@[simp] theorem damage_leader (a : Offense) (n : Nat) :
    damage (a.boost n) .leader = a.dmg := rfl

@[simp] theorem damage_character (a : Offense) (n : Nat) :
    damage (a.boost n) .character = a.power + n := rfl

/-- Damage counters are cleared at end of turn. Life is tracked separately. -/
def remaining (hp wounds : Nat) := hp - wounds

theorem remaining_zero (hp wounds : Nat) :
    remaining hp wounds = 0 ↔ hp ≤ wounds := Nat.sub_eq_zero_iff_le

theorem successive_hits (hp wounds d : Nat) :
    remaining hp (wounds + d) = remaining hp wounds - d := (Nat.sub_sub ..).symm

@[simp] theorem no_wounds (hp : Nat) : remaining hp 0 = hp := by simp [remaining]

end NarutoCard

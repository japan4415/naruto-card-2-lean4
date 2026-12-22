module

public import NarutoCard.Model.State

@[expose] public section

namespace NarutoCard

/-- Decision rules are data. Their relational semantics below does not call eval. -/
inductive Plan (α : Type) where
  | give (a : α)
  | check (P : Prop) [Decidable P] (why : String) (rest : P → Plan α)
  | question (why : String)
  | missing (why : String)

namespace Plan
variable {α β : Type}

def bind (p : Plan α) (f : α → Plan β) : Plan β :=
  match p with
  | .give a => f a
  | @Plan.check _ P _inst msg k => .check P msg (fun h => bind (k h) f)
  | .question q => .question q
  | .missing m => .missing m

instance : Monad Plan where
  pure := .give
  bind := bind

def need (P : Prop) [Decidable P] (why : String) : Plan (PLift P) :=
  .check P why (fun h => .give ⟨h⟩)

def deny (why : String) : Plan α := .check False why False.elim

def known (o : Option α) (q : String) : Plan α :=
  match o with
  | some a => .give a
  | none => .question q

def printed (o : Option α) (why : String) : Plan α :=
  match o with
  | some a => .give a
  | none => .missing why

def eval : Plan α → Outcome α
  | .give a => .ok a
  | @Plan.check _ P _inst msg k => if h : P then (k h).eval else .illegal msg
  | .question q => .unresolved q
  | .missing m => .unsupported m

inductive Allows : Plan α → α → Prop where
  | give (a) : Allows (.give a) a
  | check {P : Prop} [Decidable P] {msg k a} (h : P) :
      Allows (k h) a → Allows (.check P msg k) a

inductive Rejects : Plan α → String → Prop where
  | here {P : Prop} [Decidable P] {msg k} (h : ¬P) : Rejects (.check P msg k) msg
  | later {P : Prop} [Decidable P] {msg k r} (h : P) :
      Rejects (k h) r → Rejects (.check P msg k) r

/-- Only the premises actually needed for this input must be settled. -/
def Covered : Plan α → Prop
  | .give _ => True
  | @Plan.check _ P _ _ k => ∀ h : P, (k h).Covered
  | .question _ | .missing _ => False

variable {p : Plan α} {a : α} {r : String}

theorem eval_ok : p.eval = .ok a ↔ p.Allows a := by
  constructor
  · induction p with
    | give x => simp [eval]; rintro rfl; constructor
    | check P msg k ih =>
      rw [eval]
      split
      · next h => exact fun e => .check h (ih h e)
      · simp
    | _ => simp [eval]
  · intro h
    induction h with
    | give => rfl
    | check h _ ih => simp [eval, h, ih]

theorem eval_illegal : p.eval = .illegal r ↔ p.Rejects r := by
  constructor
  · induction p with
    | check P msg k ih =>
      rw [eval]
      split
      · next h => exact fun e => .later h (ih h e)
      · next h => intro e; cases e; exact .here h
    | _ => simp [eval]
  · intro h
    induction h with
    | here h => simp [eval, h]
    | later h _ ih => simp [eval, h, ih]

theorem decides (h : p.Covered) : (∃ x, p.eval = .ok x) ∨ (∃ m, p.eval = .illegal m) := by
  induction p with
  | give a => exact .inl ⟨a, rfl⟩
  | check P msg k ih =>
    rw [eval]
    split
    · next hp => exact ih hp (h hp)
    · exact .inr ⟨msg, rfl⟩
  | _ => simp [Covered] at h

theorem Allows.covered (h : p.Allows a) : p.Covered := by
  induction h with
  | give => trivial
  | check _ _ ih => exact fun _ => ih

theorem eval_bind (f : α → Plan β) :
    (p.bind f).eval = match p.eval with
      | .ok x => (f x).eval
      | .illegal m => .illegal m
      | .unresolved q => .unresolved q
      | .unsupported m => .unsupported m := by
  induction p with
  | check P msg k ih => by_cases h : P <;> simp [bind, eval, h, ih]
  | _ => rfl

end Plan
end NarutoCard

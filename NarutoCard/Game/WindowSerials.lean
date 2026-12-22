import NarutoCard.Game.ResponseValidity

namespace NarutoCard
variable {cfg : Config} {b : Board} {e f : Edit cfg b} {w v : Window}
    {t : Turn} {r : Reply} {ctrl : Control}

def Window.Numbered (w : Window) : Prop :=
  w.pending.map Activation.serial = (List.range w.pending.length).reverse

theorem Window.Numbered.fresh (h : w.Numbered) : w.Fresh := by
  simp [Window.Fresh, show w.pending.map Activation.serial = _ from h]

theorem Edit.Response.numbered (res : e.Response t w r f v) (prev : w.Numbered) :
    v.Numbered := by
  obtain ⟨s, _, _, _, _, _, _, _, _, rfl⟩ := res
  simp [Window.Numbered, Window.after, activation, List.range_succ,
    show w.pending.map Activation.serial = _ from prev]

def Control.Numbered : Control → Prop
  | .window w => w.Numbered
  | _ => True

theorem Queue.next_numbered (q : Queue) : q.next.Numbered := by
  unfold next; split
  · trivial
  · split <;> trivial

theorem Window.pass_numbered {rules : Rulings} (prev : w.Numbered)
    (ok : (w.pass rules).eval = .ok ctrl) : ctrl.Numbered := by
  unfold pass at ok
  split at ok
  · cases ok; exact prev
  · obtain ⟨q, _, eq⟩ := Plan.eval_bind_ok.mp ok
    cases eq
    exact q.next_numbered

theorem Edit.automatic_numbered {c : Control} (ok : (e.automatic t c).eval = .ok (f, ctrl)) :
    ctrl.Numbered := by
  cases c <;> simp only [automatic, Bind.bind, Plan.eval_bind_ok, Pure.pure, Plan.eval,
    Outcome.ok.injEq, Prod.mk.injEq, Plan.deny, ↓reduceDIte, reduceCtorEq] at ok
  case phase phase =>
    cases phase <;> simp [Plan.eval_bind_ok, Plan.eval] at ok
    case' draw => obtain ⟨_, _, _, _, ok⟩ := ok
    all_goals rw [← ok.2]; trivial
  case declared =>
    obtain ⟨_, opened, _, rfl⟩ := ok
    simp only [openWindow] at opened
    split at opened
    · cases opened; trivial
    · obtain ⟨_, _, eq⟩ := Plan.eval_bind_ok.mp opened
      cases eq; rfl
  case resolving =>
    obtain ⟨⟨_, q⟩, _, result⟩ := ok
    dsimp only at result
    split at result
    · split at result <;> try contradiction
      cases result; trivial
    · cases result; exact q.next_numbered
  case combat =>
    obtain ⟨_, _, _, rfl⟩ := ok
    trivial

end NarutoCard

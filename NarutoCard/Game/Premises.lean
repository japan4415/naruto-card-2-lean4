import NarutoCard.Game.Edit

namespace NarutoCard

/-- Mandatory premises, independent of whether the required rulings or
    printed data are known. In particular a question is not a prohibition. -/
def Plan.Premises {α : Type} : Plan α → Prop
  | .give _ | .question _ | .missing _ => True
  | @Plan.check _ P _ _ k => P ∧ ∀ h : P, (k h).Premises

theorem Plan.Premises.bind {α β : Type} {p : Plan α} (hp : p.Premises)
    {f : α → Plan β} (hf : ∀ a, (f a).Premises) : (p.bind f).Premises := by
  induction p with
  | give x => exact hf x
  | check P _ k ih => exact ⟨hp.1, fun h => ih h (hp.2 h)⟩
  | _ => trivial

theorem Plan.Premises.no_reject {α : Type} {p : Plan α} {r : String}
    (h : p.Premises) (bad : p.Rejects r) : False := by
  induction bad with
  | here neg => exact neg h.1
  | later hp _ ih => exact ih (h.2 hp)

theorem Plan.Premises.fold {α β : Type} (xs : List α) (f : β → α → Plan β)
    (s : β) (step : ∀ b a, (f b a).Premises) :
    (xs.foldlM f s).Premises := by
  induction xs generalizing s with
  | nil => trivial
  | cons a xs ih => exact (step s a).bind ih

theorem Plan.printed_premises {α : Type} (o : Option α) (why : String) :
    (printed o why).Premises := by cases o <;> trivial

theorem Plan.known_premises {α : Type} (o : Option α) (why : String) :
    (known o why).Premises := by cases o <;> trivial

namespace Edit
variable {cfg : Config} {b : Board}

theorem move_premises (hb : Board.OK cfg b) (e : Edit cfg b) (p : Seat)
    {src dst : Zone} {id : CardId} (ne : src ≠ dst) (mem : id ∈ (e.board p).zones src)
    (out : dst ≠ .support) : (e.move p src dst id).Premises := by
  refine ⟨⟨ne, mem⟩, fun _ => ⟨?_, fun _ => trivial⟩⟩
  intro demo
  have bound := (e.keep hb p).2.2.2.2 demo
  rw [Zones.transfer_eq, Zones.put_other out.symm]
  by_cases eq : src = .support
  · subst src
    rw [Zones.put_same]
    exact Nat.le_trans (List.erase_sublist.length_le) bound
  · rw [Zones.put_other (Ne.symm eq)]
    exact bound

end Edit
end NarutoCard

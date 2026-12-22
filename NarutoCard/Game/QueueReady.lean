import NarutoCard.Rules.Victory

namespace NarutoCard
variable {cfg : Config} {t : Turn} {b : Board} {w : Window} {q : Queue}

/-- The invariants shared by a response window, a suspended inspection
    and the next control point. An empty queue is allowed here. -/
def Queue.Ready (cfg : Config) (t : Turn) (b : Board) (q : Queue) : Prop :=
  q.attack.all (fun a => a.aligned t) = true ∧
  (q.pending.map Activation.serial).Nodup ∧
  q.ids.all (fun id => (cfg.roster id.owner).all.contains id) = true ∧
  q.pending.all (fun a => decide (a.recorded cfg)) = true ∧
  (q.pending.map (fun a => a.reply.card)).Nodup ∧
  (q.pending.flatMap (fun a => a.reply.cost)).Nodup ∧
  q.pending.all (Activation.committed b) = true

theorem Window.ready (valid : (Control.window w).valid cfg t b = true) :
    Queue.Ready cfg t b ⟨w.attack, w.pending⟩ := by
  simp only [Control.valid_spec, Control.aligned, Bool.and_eq_true, decide_eq_true_eq,
    Control.activations, Control.ids] at valid
  exact ⟨valid.1.1.1, valid.1.2, valid.2⟩

theorem Queue.Ready.perm {xs : List Activation} (ready : q.Ready cfg t b)
    (order : q.pending.Perm xs) : Queue.Ready cfg t b ⟨q.attack, xs⟩ := by
  simpa only [Ready, Queue.ids, List.all_append, (order.map Activation.serial).nodup_iff,
    (order.map (fun a => a.reply.card)).nodup_iff,
    (order.flatMap_right (fun a => a.reply.cost)).nodup_iff,
    (order.flatMap_right Activation.ids).all_eq, order.all_eq] using ready

theorem Queue.Ready.next (ready : q.Ready cfg t b) : q.next.valid cfg t b = true := by
  obtain ⟨attack, _ | ⟨a, tail⟩⟩ := q
  · cases attack <;> simp [Ready, Queue.ids, Queue.next, Control.valid_spec,
      Control.aligned, Control.activations, Control.ids] at ready ⊢
    exact ready
  · simp only [Ready, Queue.ids, Queue.next, Control.valid_spec, Control.aligned,
      Control.activations, Control.ids, List.flatMap_cons, List.map_cons,
      List.all_append, Bool.and_eq_true, decide_eq_true_eq] at ready ⊢
    exact ⟨⟨ready.1, ready.2.1⟩, and_left_comm.mp ready.2.2.1, ready.2.2.2⟩

end NarutoCard

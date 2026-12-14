import LeanNginx.ShellModel
/-!
# Laws of the shell model

The lemmas about `run` and `Sat` (the model's definitions are in `LeanNginx/ShellModel.lean`,
SPECS). Moved here from `ShellModel.lean` unchanged so that SPECS holds definitions only.
-/

namespace LeanNginx.Model
open LeanNginx LeanNginx.Shell

theorem run_mk {α : Type} (f : World → Except IO.Error α × World) (w : World) : run (mk f) w = f w := rfl

theorem run_pure {α : Type} (a : α) (w : World) : run (pure a : M α) w = (.ok a, w) := rfl

theorem run_throw {α : Type} (e : IO.Error) (w : World) : run (throw e : M α) w = (.error e, w) := rfl

theorem run_bind {α β : Type} (x : M α) (f : α → M β) (w : World) :
    run (x >>= f) w = match run x w with
      | (.ok a, w') => run (f a) w'
      | (.error e, w') => (.error e, w') := by
  simp only [run, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, StateT.run,
    StateT.bind]
  rcases h : x w with ⟨r, w'⟩
  cases r <;> rfl

theorem run_tryCatch {α : Type} (x : M α) (h : IO.Error → M α) (w : World) :
    run (tryCatch x h) w = match run x w with
      | (.ok a, w') => (.ok a, w')
      | (.error e, w') => run (h e) w' := by
  simp only [run, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    ExceptT.tryCatch, ExceptT.run, ExceptT.mk, StateT.run, bind, StateT.bind]
  rcases hx : x w with ⟨r, w'⟩
  cases r <;> rfl

theorem Sat.mono {α : Type} {x : M α} {Q Q' : Except IO.Error α → List Ev → Prop}
    (h : Sat x Q) (hq : ∀ r es, Q r es → Q' r es) : Sat x Q' := by
  intro w hw
  obtain ⟨hi, es, ht, hq'⟩ := h w hw
  exact ⟨hi, es, ht, hq _ _ hq'⟩

theorem Sat.pure {α : Type} {a : α} {Q : Except IO.Error α → List Ev → Prop} (h : Q (.ok a) []) :
    Sat (Pure.pure a : M α) Q := by
  intro w hw
  rw [run_pure]
  exact ⟨hw, [], by simp, h⟩

theorem Sat.throw {α : Type} {e : IO.Error} {Q : Except IO.Error α → List Ev → Prop}
    (h : Q (.error e) []) : Sat (MonadExcept.throw e : M α) Q := by
  intro w hw
  exact ⟨hw, [], by simp [run_throw], h⟩

theorem Sat.bind {α β : Type} {x : M α} {f : α → M β} {Q1 : Except IO.Error α → List Ev → Prop}
    {Q : Except IO.Error β → List Ev → Prop} (hx : Sat x Q1)
    (hok : ∀ a es1, Q1 (.ok a) es1 → Sat (f a) (fun r es2 => Q r (es1 ++ es2)))
    (herr : ∀ e es1, Q1 (.error e) es1 → Q (.error e) es1) : Sat (x >>= f) Q := by
  intro w hw
  obtain ⟨hi, es1, ht, hq⟩ := hx w hw
  rw [run_bind]
  rcases hr : run x w with ⟨r, w'⟩
  rw [hr] at hi ht hq
  cases r with
  | error e => exact ⟨hi, es1, ht, herr e es1 hq⟩
  | ok a =>
    obtain ⟨hi2, es2, ht2, hq2⟩ := hok a es1 hq w' hi
    exact ⟨hi2, es1 ++ es2, by rw [ht2, ht, List.append_assoc], hq2⟩

theorem Sat.tryCatch {α : Type} {x : M α} {h : IO.Error → M α}
    {Q1 Q : Except IO.Error α → List Ev → Prop} (hx : Sat x Q1)
    (hok : ∀ a es1, Q1 (.ok a) es1 → Q (.ok a) es1)
    (herr : ∀ e es1, Q1 (.error e) es1 → Sat (h e) (fun r es2 => Q r (es1 ++ es2))) :
    Sat (tryCatch x h) Q := by
  intro w hw
  obtain ⟨hi, es1, ht, hq⟩ := hx w hw
  rw [run_tryCatch]
  rcases hr : run x w with ⟨r, w'⟩
  rw [hr] at hi ht hq
  cases r with
  | ok a => exact ⟨hi, es1, ht, hok a es1 hq⟩
  | error e =>
    obtain ⟨hi2, es2, ht2, hq2⟩ := herr e es1 hq w' hi
    exact ⟨hi2, es1 ++ es2, by rw [ht2, ht, List.append_assoc], hq2⟩

/-- An effect that appends exactly `es` and keeps the date cache. -/
theorem Sat.mk {α : Type} {f : World → Except IO.Error α × World}
    {Q : Except IO.Error α → List Ev → Prop}
    (h : ∀ w, Inv w → Inv (f w).2 ∧ ∃ es, (f w).2.tr = w.tr ++ es ∧ Q (f w).1 es) :
    Sat (mk f) Q := by
  intro w hw
  rw [run_mk]
  exact h w hw

end LeanNginx.Model

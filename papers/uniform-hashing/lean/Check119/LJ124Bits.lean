import Check119.LJ124Work
namespace LJ124
open scoped ENNReal

def bits : ℕ → ℕ → List Bool
  | 0,_ => []
  | w+1,x => decide (x%2=1) :: bits w (x/2)

def value : List Bool → ℕ
  | [] => 0
  | b::l => (if b then 1 else 0)+2*value l

@[simp] theorem length (w x : ℕ) : (bits w x).length=w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [bits,ih]

theorem read {w x : ℕ} (h : x<2^w) : value (bits w x)=x := by
  induction w generalizing x with
  | zero => rw [pow_zero] at h;change 0=x;omega
  | succ w ih =>
    rw [pow_succ] at h
    simp only [bits,value,decide_eq_true_eq,ih (show x/2<2^w by omega)]
    split <;> omega

theorem short (x : List Bool) : value x < 2^x.length := by
  induction x with
  | nil => decide
  | cons b l h =>
    rw [List.length_cons,pow_succ,value]
    split <;> omega

@[simp] theorem back (x : List Bool) : bits x.length (value x)=x := by
  induction x with
  | nil => rfl
  | cons b l h =>
    rw [List.length_cons,bits,value]
    have q : ((if b then 1 else 0)+2*value l)/2=value l := by split <;> omega
    rw [q,h]
    cases b <;> simp

theorem stops {X : Type} (f : X → ℕ) (inj : Function.Injective f) {w : ℕ}
    (h : ∀ x,f x<2^w) : Stops (fun x => bits w (f x)) := by
  intro i j u v e
  have a := congrArg value (List.append_inj_left e (by simp))
  rw [read (h i),read (h j)] at a
  exact inj a

def uniformCode (w V : ℕ) (x : Fin (2^w-V) ⊕ Fin V) : List Bool :=
  bits w (Sum.elim (fun a : Fin (2^w-V) => V+a.val) Fin.val x)

theorem interval {w V : ℕ} (le : V≤2^w) : Stops (uniformCode w V) := by
  apply stops
  · rintro (a|a) (b|b) e <;> simp at e ⊢ <;> omega
  · rintro (a|a) <;> simp <;> omega

end LJ124

import Check119.LJ124Bits
import Mathlib.Data.Nat.Log
namespace LJ124
structure Pack (X : Type) (w : ℕ) where
  enc : X → List Bool
  size : ∀ x,(enc x).length=w
  inj : Function.Injective enc

variable {X Y : Type} {a b : ℕ}
def word (n : ℕ) : Pack (Fin n) (Nat.clog 2 n) where
  enc x := bits (Nat.clog 2 n) x.val
  size _ := length _ _
  inj := by
    intro x y e
    have l := congrArg value e
    rw [read (x.isLt.trans_le (Nat.le_pow_clog (by decide : 1<2) n)),
        read (y.isLt.trans_le (Nat.le_pow_clog (by decide : 1<2) n))] at l
    exact Fin.ext l

def Pack.prod (A : Pack X a) (B : Pack Y b) : Pack (X × Y) (a+b) where
  enc x := A.enc x.1 ++ B.enc x.2
  size _ := by simp [A.size,B.size]
  inj := by
    intro x y e
    have q := List.append_inj_left e (by simp [A.size])
    exact Prod.ext (A.inj q) (B.inj (List.append_inj_right e (by simp [A.size])))

theorem many (A : Pack X a) (xs : List X) : (xs.flatMap A.enc).length=xs.length*a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [A.size,ih,add_mul,add_comm]

theorem recover (A : Pack X a) {xs ys : List X} (h : xs.length=ys.length)
    (e : xs.flatMap A.enc=ys.flatMap A.enc) : xs=ys := by
  induction xs generalizing ys with
  | nil => simpa using h.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.flatMap_cons] at e
      exact congrArg₂ List.cons (A.inj (List.append_inj_left e (by simp [A.size])))
        (ih (by simpa using h) (List.append_inj_right e (by simp [A.size])))

def Pack.vector (A : Pack X a) (n : ℕ) : Pack (Fin n → X) (n*a) where
  enc x := (List.ofFn x).flatMap A.enc
  size _ := by rw [many,List.length_ofFn]
  inj := by
    intro x y e
    exact List.ofFn_injective (recover A (by simp) e)

def unary : List ℕ → List Bool
  | [] => []
  | n::ns => List.replicate n true ++ false :: unary ns

theorem run (i j : ℕ) (u v : List Bool)
    (e : List.replicate i true ++ false :: u=List.replicate j true ++ false :: v) :
    i=j ∧ u=v := by
  induction i generalizing j with
  | zero => cases j <;> simp [List.replicate_succ] at e ⊢; exact e
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ] at e
    | succ j =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at e
      exact ⟨congrArg Nat.succ (ih j e).1,(ih j e).2⟩

theorem parse {l r : List ℕ} (h : l.length=r.length) (u v : List Bool)
    (e : unary l ++ u=unary r ++ v) : l=r ∧ u=v := by
  induction l generalizing r with
  | nil => cases r <;> simp [unary] at *
           exact e
  | cons i l ih =>
    cases r with
    | nil => simp at h
    | cons j r =>
      simp only [unary,List.append_assoc,List.cons_append] at e
      obtain ⟨q,p⟩ := run _ _ _ _ e
      obtain ⟨s,f⟩ := ih (by simpa using h) p
      exact ⟨congrArg₂ List.cons q s,f⟩
end LJ124

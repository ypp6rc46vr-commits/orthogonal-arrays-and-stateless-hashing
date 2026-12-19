import Check119.LJ124Pack
namespace LJ124
variable {X : Type} {w t : ℕ}

def counts (l : List (List X)) := l.map List.length

theorem totalSize (l : List (List X)) :
    (unary (counts l)).length=l.flatten.length+l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [counts,List.map_cons,unary,List.length_append,List.length_replicate,
      List.length_cons,List.flatten_cons] at ih ⊢
    omega

theorem splitRows {l r : List (List X)} (c : counts l=counts r) (f : l.flatten=r.flatten) : l=r := by
  induction l generalizing r with
  | nil => cases r <;> simp [counts] at *
  | cons x l ih =>
    cases r with
    | nil => simp [counts] at c
    | cons y r =>
      simp only [counts,List.map_cons,List.cons.injEq] at c
      simp only [List.flatten_cons] at f
      exact congrArg₂ List.cons (List.append_inj_left f c.1) (ih c.2 (List.append_inj_right f c.1))

abbrev Rows (X : Type) (t : ℕ) := {l : List (List X) // l.length=t ∧ l.flatten.length≤4*t}

def headBits (l : Rows X t) :=
  unary (counts l.val) ++ List.replicate (4*t-l.val.flatten.length) false

theorem headSize (l : Rows X t) : (headBits l).length=5*t := by
  rw [headBits,List.length_append,List.length_replicate,totalSize,l.property.1]
  have := l.property.2
  omega

def packed (A : Pack X w) (t : ℕ) : Pack (Rows X t) (5*t+4*t*w) where
  enc l := headBits l ++ (l.val.flatten.flatMap A.enc ++
    List.replicate ((4*t-l.val.flatten.length)*w) false)
  size l := by
    rw [List.length_append,headSize,List.length_append,many,List.length_replicate,
        ← Nat.add_mul,Nat.add_sub_of_le l.property.2]
  inj := by
    intro l r e
    have h := List.append_inj_left e (by rw [headSize,headSize])
    have c : counts l.val=counts r.val :=
      (parse (by simp [counts,l.property.1,r.property.1]) _ _ h).1
    have s : l.val.flatten.length=r.val.flatten.length := by
      have a := totalSize l.val
      rw [c,totalSize,l.property.1,r.property.1] at a
      omega
    have d := List.append_inj_right e (by rw [headSize,headSize])
    exact Subtype.ext (splitRows c (recover A s (List.append_inj_left d (by rw [many,many,s]))))
end LJ124

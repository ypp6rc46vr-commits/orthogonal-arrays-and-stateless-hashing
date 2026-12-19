import Check119.StocPeak
namespace StocPeak119

variable (x : ℕ → ℕ) (m t : ℕ)

def up (k : ℕ) : Prop := k < t ∧ x k < m ∧ (k = 0 ∨ x (k-1) < x k)
def down (k j : ℕ) : Prop :=
  k+j < t ∧ x (k+j) < m ∧ (j = 0 ∨ x (k+j) < x (k+j-1))

instance (k : ℕ) : Decidable (up x m t k) := by unfold up; infer_instance
instance (k j : ℕ) : Decidable (down x m t k j) := by unfold down; infer_instance

def countStep (z : ℕ × ℕ) := (z.1,z.2+1)

def climb : ℕ → ℕ → ℕ × ℕ
  | 0, k => (k,0)
  | f+1, k => if up x m t k then countStep (climb f (k+1)) else (k,1)

/-- u is the number of unskipped prefix positions, j the accepted suffix length. -/
def descend (k : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, j => (j,0)
  | f+1, u, j =>
    if down x m t k j then
      if u = 0 ∨ x (u-1) < x (k+j) then countStep (descend k f u (j+1))
      else if x (k+j) < x (u-1) then countStep (descend k f (u-1) j)
      else (j,1)
    else (j,1)

theorem climb_spec (f k : ℕ) (g : Good (· < m) x t k) (fuel : t < k+f) :
    (climb x m t f k).1 = rise (· < m) x t ∧ (climb x m t f k).2 ≤ f := by
  induction f generalizing k with
  | zero => have := g.1; omega
  | succ f ih =>
    rw [climb]
    split
    next h =>
      have a : Good (· < m) x t (k+1) := by
        refine ⟨h.1,fun i hi => ?_⟩
        rcases (show i ≤ k by omega).eq_or_lt with e|e
        · subst i
          refine ⟨h.2.1,fun b hb => ?_⟩
          have z := h.2.2.resolve_left (by omega)
          rcases (show b ≤ k-1 by omega).eq_or_lt with r|r
          · rw [r]; exact z
          exact (((g.2 (k-1) (by omega)).2 b r).trans z)
        exact g.2 i e
      have q := ih _ a (by omega)
      exact ⟨q.1,Nat.succ_le_succ q.2⟩
    next h =>
      refine ⟨((good_iff (· < m) x t k).mp g).antisymm ?_,Nat.succ_pos _⟩
      by_contra big
      have a := (good_iff (· < m) x t (k+1)).mpr (by omega)
      exact h ⟨a.1,(a.2 k (by omega)).1,or_iff_not_imp_left.mpr
        (fun _ => (a.2 k (by omega)).2 (k-1) (by omega))⟩

theorem descend_spec (k f u j : ℕ) (g : Good (· < m) x t k) (len : u ≤ k)
    (a : Tail (· < m) x t k j)
    (skip : down x m t k j → ∀ b < k, u ≤ b → x (k+j) < x b) (fuel : t+u < k+j+f) :
    (descend x m t k f u j).1 = run (· < m) x t k ∧ (descend x m t k f u j).2 ≤ f := by
  induction f generalizing u j with
  | zero => have := a.1; omega
  | succ f ih =>
    have stop (fail : ¬ Tail (· < m) x t k (j+1)) : j = run (· < m) x t k := by
      have b := (tail_iff (· < m) x t k j g).mp a
      have c := mt (tail_iff (· < m) x t k (j+1) g).mpr fail
      omega
    rw [descend]
    split
    next h =>
      split
      next take =>
        have nextTail : Tail (· < m) x t k (j+1) := by
          refine ⟨by have := h.1; omega, fun i hi => ?_⟩
          rcases (show i ≤ k+j by omega).eq_or_lt with e|e
          · subst i
            refine ⟨h.2.1,fun b hb => ?_⟩
            by_cases l : b < k
            · refine ⟨?_,fun z => by omega⟩
              rcases lt_or_ge b u with z|z
              · have small := take.resolve_left (by omega)
                rcases (show b ≤ u-1 by omega).eq_or_lt with r|r
                · rw [r]; exact small.ne
                exact ((((g.2 (u-1) (by omega)).2 b r).trans small).ne)
              exact (skip h b l z).ne'
            have d : x (k+j) < x b := by
              have small := h.2.2.resolve_left (by omega)
              rcases (show b ≤ k+j-1 by omega).eq_or_lt with r|r
              · rw [r]; exact small
              exact small.trans (((a.2 (k+j-1) (by omega)).2 b r).2 (by omega))
            exact ⟨d.ne',fun _ => d⟩
          exact a.2 i e
        have q := ih u _ len nextTail (fun d b hb r => by
          apply lt_trans _ (skip h b hb r)
          simpa only [show k+(j+1)-1=k+j by omega] using d.2.2.resolve_left (by omega))
          (by omega)
        exact ⟨q.1,Nat.succ_le_succ q.2⟩
      next n =>
        have un : u ≠ 0 := fun z => n (Or.inl z)
        split
        next move =>
          have q := ih (u-1) _ (by omega) a (fun h' b hb r => by
            by_cases b1 : b = u-1
            · rw [b1]; exact move
            exact skip h' b hb (by omega)) (by omega)
          exact ⟨q.1,Nat.succ_le_succ q.2⟩
        next stay =>
          have rev : ¬ x (u-1) < x (k+j) := fun z => n (Or.inr z)
          exact ⟨stop (fun c => ((c.2 (k+j) (by omega)).2 (u-1) (by omega)).1
            ((le_of_not_gt stay).antisymm (le_of_not_gt rev))),Nat.succ_pos _⟩
    next h =>
      exact ⟨stop (fun c => h ⟨by have := c.1; omega,(c.2 (k+j) (by omega)).1,
        or_iff_not_imp_left.mpr (fun _ =>
          ((c.2 (k+j) (by omega)).2 (k+j-1) (by omega)).2 (by omega))⟩),Nat.succ_pos _⟩

def linear : ℕ × ℕ :=
  let b := climb x m t (t+1) 0
  if b.1 = 0 then b else
    let r := descend x m t b.1 (t+1) b.1 0
    (b.1-r.1%2,b.2+r.2)

theorem linear_spec :
    (linear x m t).1 = pick (· < m) x t ∧ (linear x m t).2 ≤ 2*(t+1) := by
  have a := climb_spec x m t (t+1) 0 ⟨Nat.zero_le _,fun _ _ => by omega⟩ (by omega)
  have b := good_rise (· < m) x t
  have c := descend_spec x m t _ (t+1) _ 0 b le_rfl
    (initial_tail _ _ _ _ b (by decide : 0 ≤ 1)) (fun _ _ _ _ => by omega) (by omega)
  simp only [linear,pick,a.1]
  split
  next z => exact ⟨a.1.trans z, by have := a.2; omega⟩
  next => exact ⟨by simp only [c.1],by have := a.2; have := c.2; dsimp only; omega⟩

end StocPeak119
#print axioms StocPeak119.climb_spec
#print axioms StocPeak119.descend_spec
#print axioms StocPeak119.linear_spec

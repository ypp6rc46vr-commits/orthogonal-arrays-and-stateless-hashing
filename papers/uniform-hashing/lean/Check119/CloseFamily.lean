import Check119.ClosePrefix

namespace CloseDual119
open Finset Function LinearPrefix119
variable {n t : ℕ} [NeZero n] {δ κ α β γ L S Y : Type}
  [Fintype δ] [Fintype κ] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq δ] [DecidableEq κ] [DecidableEq γ]

def blocks (γ : Type) [DecidableEq γ] (B : δ → κ → ZMod n)
    (r : γ × δ) (c : γ × κ) := if c.1 = r.1 then B r.2 c.2 else 0

omit [NeZero n] [DecidableEq δ] [DecidableEq κ] in
theorem allBlocks {B : δ → κ → ZMod n} (dist : distance B t) :
    distance (blocks γ B) t := by
  intro v h
  obtain ⟨⟨i,j⟩,ne⟩ := Function.ne_iff.mp h
  let u : V n κ := fun a => v (i,a)
  have hn : u ≠ 0 := fun e => ne (congrFun e j)
  have id (d : δ) : dot v (blocks γ B (i,d)) = dot u (B d) := by
    rw [dot,Fintype.sum_prod_type,sum_eq_single i]
    · simp [dot,blocks,u]
    · intro b _ hb
      simp [blocks,hb]
    simp
  let f : δ → γ × δ := fun d => (i,d)
  apply lt_of_lt_of_le (dist u hn)
  apply card_le_card_of_injOn f
  · intro d hd
    apply mem_filter.mpr
    exact ⟨mem_univ _,by rw [show f d = (i,d) by rfl,id];exact (mem_filter.mp hd).2⟩
  intro a _ b _ e
  exact congrArg Prod.snd e

variable [Fintype L] [Fintype Y] [DecidableEq Y] [DecidableEq α] [DecidableEq β]

theorem uniform {B : δ → κ → ZMod n} (dist : distance B t)
    (code : L → V n (γ × κ)) (inj : Injective code) (tail : L → S)
    (f : α ↪ γ × δ) (g : β ↪ γ × κ) (small : Fintype.card α ≤ t)
    (τ : S → Y) (law : ∀ y, Fintype.card Y *
      (univ.filter (fun l => τ (tail l) = y)).card = Fintype.card L) :
    let R := row code (transpose (blocks γ B)) tail
    Injective R ∧ ∀ (x : V n (α ⊕ β)) (y : Y),
      Fintype.card (V n (α ⊕ β) × Y) * (univ.filter (fun r =>
        (readAt f g (R r).1, τ (R r).2) = (x,y))).card =
        Fintype.card (L × V n (γ × δ)) := by
  exact ⟨decode inj _ _,fun x y => joint _ _ _ _ _ (full (allBlocks dist) f g small) x y (law y)⟩
end CloseDual119
#print axioms CloseDual119.allBlocks
#print axioms CloseDual119.uniform

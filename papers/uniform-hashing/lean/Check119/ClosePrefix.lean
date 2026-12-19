import Check119.CloseDual
namespace CloseDual119
open Finset Function
variable {n t : ℕ} [NeZero n] {δ κ α β : Type}
  [Fintype δ] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq δ] [DecidableEq κ]
abbrev V (n : ℕ) (ι : Type) := ι → ZMod n

def distance (B : δ → κ → ZMod n) (t : ℕ) : Prop :=
  ∀ v : V n κ, v ≠ 0 → t < (univ.filter (fun d => dot v (B d) ≠ 0)).card

def transpose (B : δ → κ → ZMod n) : V n δ →+ V n κ where
  toFun z j := ∑ d, z d * B d j
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_mul,sum_add_distrib]

def readAt (f : α ↪ δ) (g : β ↪ κ) : V n δ × V n κ →+ V n (α ⊕ β) where
  toFun x := Sum.elim (x.1 ∘ f) (x.2 ∘ g)
  map_zero' := by ext i; cases i <;> rfl
  map_add' := by intros; ext i; cases i <;> rfl

def proj (B : δ → κ → ZMod n) (f : α ↪ δ) (g : β ↪ κ) : V n δ →+ V n (α ⊕ β) where
  toFun z := readAt f g (z,-transpose B z)
  map_zero' := by simp; exact map_zero (readAt f g)
  map_add' := by
    intro x y
    rw [← map_add (readAt f g)]
    simp [Prod.mk_add_mk,add_comm]

theorem full {B : δ → κ → ZMod n} (dist : distance B t) (f : α ↪ δ) (g : β ↪ κ)
    (small : Fintype.card α ≤ t) : Surjective (proj B f g) := by
  classical
  apply onto
  intro v van
  let w : V n κ := fun j => ∑ b, if g b = j then v (.inr b) else 0
  have wg (b : β) : w (g b) = v (.inr b) := by simp [w,g.injective.eq_iff]
  have de (d : δ) : dot w (B d) = ∑ b, v (.inr b) * B d (g b) := by
    unfold dot w
    simp_rw [sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  have id (d : δ) : (∑ a, if f a = d then v (.inl a) else 0) = dot w (B d) := by
    let u : V n δ := fun i => if i = d then 1 else 0
    have col (j : κ) : transpose B u j = B d j := by
      change (∑ i, u i * B i j) = _
      simp [u,ite_mul]
    have h := van u
    rw [dot,Fintype.sum_sum_type] at h
    change (∑ a, v (.inl a) * u (f a)) + (∑ b, v (.inr b) * -(transpose B u (g b))) = 0 at h
    simp only [col,mul_neg,sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero] at h
    rw [de,← h]
    simp [u,mul_ite]
  have wz : w = 0 := by
    by_contra h
    apply (not_le.mpr (dist w h))
    have inc : univ.filter (fun d => dot w (B d) ≠ 0) ⊆ univ.image f := by
      intro d hd
      by_contra a
      apply (mem_filter.mp hd).2
      rw [← id]
      exact sum_eq_zero (fun i _ => if_neg (fun e => a (mem_image.mpr ⟨i,mem_univ _,e⟩)))
    exact (card_le_card inc).trans (card_image_le.trans (by simpa using small))
  funext i
  cases i with
  | inr b => rw [← wg,wz]; rfl
  | inl a =>
    have h := id (f a)
    simpa [f.injective.eq_iff,wz,dot] using h
end CloseDual119
#print axioms CloseDual119.full

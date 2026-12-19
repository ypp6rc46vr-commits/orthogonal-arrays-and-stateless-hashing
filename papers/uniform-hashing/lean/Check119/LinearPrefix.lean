import Check119.OARandom

namespace LinearPrefix119
open Finset Function
variable {L Z A S X Y : Type} [AddCommGroup Z] [AddCommGroup A] [AddCommGroup X]

def row (code : L → A) (g : Z →+ A) (tail : L → S) (r : L × Z) :=
  ((r.2,code r.1 - g r.2),tail r.1)

theorem decode {code : L → A} (inj : Injective code) (g : Z →+ A) (tail : L → S) :
    Injective (row code g tail) := by
  rintro ⟨l,z⟩ ⟨l',z'⟩ h
  simp only [row,Prod.mk.injEq] at h
  obtain ⟨⟨rfl,e⟩,-⟩ := h
  rw [inj (sub_left_inj.mp e)]

variable [Fintype L] [Fintype Z] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem conditional (π : Z × A →+ X) (g : Z →+ A)
    (onto : Surjective (fun z => π (z,-g z))) (a : A) (x : X) :
    Fintype.card X * (univ.filter (fun z => π (z,a-g z) = x)).card = Fintype.card Z := by
  classical
  let f (z : Z) := π (z,-g z)
  have add (u v : Z) : f (u+v) = f u + f v := by
    unfold f
    rw [← map_add]
    simp [Prod.mk_add_mk,add_comm]
  have c := OARandom119.fiber_card f onto add
  refine Eq.trans ?_ c
  congr 1
  obtain ⟨d,hd⟩ := onto (x-π (0,a))
  symm
  apply card_equiv (Equiv.addRight d)
  intro z
  have e : π (z+d,a-g (z+d)) = f z + (x-π (0,a)) + π (0,a) := by
    rw [← hd]
    change _ = f z + f d + _
    rw [← add]
    unfold f
    rw [← map_add]
    simp [Prod.mk_add_mk,sub_eq_add_neg,add_comm]
  simp only [mem_filter,mem_univ,true_and,Equiv.coe_addRight,e]
  simp [add_assoc]

theorem joint (code : L → A) (g : Z →+ A) (tail : L → S)
    (π : Z × A →+ X) (τ : S → Y) (onto : Surjective (fun z => π (z,-g z)))
    (x : X) (y : Y) (law : Fintype.card Y * (univ.filter (fun l => τ (tail l) = y)).card =
    Fintype.card L) :
    Fintype.card (X × Y) * (univ.filter (fun r : L × Z =>
      (π (row code g tail r).1, τ (row code g tail r).2) = (x,y))).card =
      Fintype.card (L × Z) := by
  have e (l : L) : Fintype.card X * (∑ z : Z,
      if (π (z,code l - g z),τ (tail l)) = (x,y) then 1 else 0 : ℕ) =
      (if τ (tail l) = y then 1 else 0) * Fintype.card Z := by
    by_cases h : τ (tail l) = y
    · simpa only [Prod.mk.injEq,h,and_true,if_true,one_mul,card_filter] using
        conditional π g onto (code l) x
    simp [h]
  rw [Fintype.card_prod,Fintype.card_prod,card_filter,Fintype.sum_prod_type,
    mul_comm (Fintype.card X),mul_assoc,mul_sum]
  simp only [row,e]
  rw [← sum_mul,← card_filter,← mul_assoc,law]
end LinearPrefix119
#print axioms LinearPrefix119.decode
#print axioms LinearPrefix119.conditional
#print axioms LinearPrefix119.joint

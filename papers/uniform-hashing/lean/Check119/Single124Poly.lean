import Mathlib.Tactic.LinearCombination
import Check119.Single124Projection
import Mathlib.FieldTheory.Separable
namespace Single124
open Finset Polynomial
variable {K : Type} [Field K] {q A t : ℕ}

def power (i : Fin t × Fin 3) :=
  7*(if i.2.val=0 then i.1.val else t+2*i.1.val+(i.2.val-1))

theorem uniquePower : Function.Injective (power (t:=t)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp only [power,Prod.mk.injEq] at *
  split_ifs at h <;> omega

theorem powerBound (i : Fin t × Fin 3) : power i ≤ 21*t-7 := by
  unfold power;split <;> omega

def digit (a : Seed q A t) (i : Fin t × Fin 3) : Fin q :=
  let p := Nat.zero_lt_of_lt (a.2 i.1).isLt
  if i.2.val=0 then a.2 i.1
  else if i.2.val=1 then ⟨(a.1 i.1).val%q,Nat.mod_lt _ p⟩
  else ⟨((a.1 i.1).val/q)%q,Nat.mod_lt _ p⟩

theorem rawDigits (cap : A≤q*q) : Function.Injective (digit (t:=t) (q:=q) (A:=A)) := by
  intro a b e
  refine Prod.ext ?_ (funext fun i => congrFun e (i,0))
  funext i
  have p : 0<q := Nat.zero_lt_of_lt (a.2 i).isLt
  have lo : (a.1 i).val%q=(b.1 i).val%q := congrArg Fin.val (congrFun e (i,1))
  have hi : ((a.1 i).val/q)%q=((b.1 i).val/q)%q := congrArg Fin.val (congrFun e (i,2))
  rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul p).mpr ((a.1 i).isLt.trans_le cap)),
      Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul p).mpr ((b.1 i).isLt.trans_le cap))] at hi
  exact Fin.ext (by rw [← Nat.mod_add_div (a.1 i).val q,lo,hi,Nat.mod_add_div])

noncomputable def body (ι : Fin q ≃ K) (a : Seed q A t) : K[X] :=
  ∑ i, C (ι (digit a i))*X^(power i)
noncomputable def poly (ι : Fin q ≃ K) (a : Seed q A t) : K[X] :=
  X^(21*t)+X+body ι a

theorem bodyBound (ι : Fin q ≃ K) (a : Seed q A t) :
    (body ι a).natDegree≤21*t-7 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans (powerBound _))

theorem degreeT (h : 0<t) (ι : Fin q ≃ K) (a : Seed q A t) :
    (poly ι a).natDegree=21*t := by
  have r : (X^(21*t)+X : K[X]).natDegree=21*t := by
    rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    rw [natDegree_X,natDegree_X_pow];omega
  rw [poly,natDegree_add_eq_left_of_natDegree_lt,r]
  rw [r];have := bodyBound ι a;omega

theorem coefficient (ι : Fin q ≃ K) (a : Seed q A t) (i : Fin t × Fin 3) :
    (body ι a).coeff (power i)=ι (digit a i) := by
  rw [body,finset_sum_coeff,sum_eq_single i]
  · simp [coeff_C_mul_X_pow]
  · intro j _ ne;rw [coeff_C_mul_X_pow,if_neg (fun e => ne (uniquePower e.symm))]
  · simp

theorem difference (ι : Fin q ≃ K) (a b : Seed q A t) (cap : A≤q*q) (h : a≠b) :
    poly ι a-poly ι b≠0 ∧ (poly ι a-poly ι b).natDegree≤21*t-7 := by
  rw [poly,poly,add_sub_add_left_eq_sub]
  refine ⟨fun e => h (rawDigits cap ?_),natDegree_sub_le _ _ |>.trans (max_le (bodyBound ι a) (bodyBound ι b))⟩
  funext i
  apply ι.injective
  rw [← coefficient,← coefficient,sub_eq_zero.mp e]

theorem slope [CharP K 7] (ι : Fin q ≃ K) (a : Seed q A t) : derivative (poly ι a)=1 := by
  have e (n : ℕ) : ((7*n:ℕ):K)=0 := by rw [Nat.cast_mul,CharP.cast_eq_zero K 7,zero_mul]
  have g : ((21*t:ℕ):K)=0 := by rw [show 21*t=7*(3*t) by ring,e]
  rw [poly,body,map_add,map_add,derivative_X_pow,derivative_X,map_sum,g,map_zero,
    zero_mul,zero_add,add_eq_left]
  apply sum_eq_zero
  intro i _
  rw [derivative_C_mul_X_pow,power,e,mul_zero,map_zero,zero_mul]

theorem actual (ι : Fin q ≃ K) (a : Seed q A t) (x : K) :
    (poly ι a).eval x=T ι a.1 a.2 x := by
  simp only [poly,body,eval_add,eval_pow,eval_X,eval_finset_sum,eval_mul,eval_C,
    Fintype.sum_prod_type,Fin.sum_univ_three]
  simp [digit,power,T,high,sum_add_distrib,pow_mul]
  <;> ring
end Single124

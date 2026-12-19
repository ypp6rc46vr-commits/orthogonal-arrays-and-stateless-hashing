import Check119.Sq124Window
import Check119.Sq124Carry
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
namespace Sq124
open Finset Polynomial
variable {K : Type} [Field K] {p e m n z w Q D t : ℕ}

def hits (m n z : ℕ) (f g : ℕ → ℕ) :=
  (range m).filter (fun i => Nat.ModEq n (z+g i) (f i))

theorem level (x : ℕ → K) (inj : Set.InjOn x (range m))
    (P : K[X]) (ne : P≠0) (base : P.eval 0=0) (deg : P.natDegree≤D) (c : K)
    [DecidableEq K] :
    ((range m).filter (fun i => P.eval (x i)=c)).card≤D := by
  have nz : P-C c ≠ 0 := by
    intro h
    have e := sub_eq_zero.mp h
    rw [e,eval_C] at base
    exact ne (by rw [e,base,map_zero])
  have le : ((range m).filter (fun i => P.eval (x i)=c)).card ≤ (P-C c).roots.toFinset.card := by
    apply card_le_card_of_injOn x
    · intro i hi
      rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots nz,IsRoot.def,eval_sub,eval_C,sub_eq_zero]
      exact (mem_filter.mp hi).2
    exact inj.mono (filter_subset _ _)
  exact le.trans ((Multiset.toFinset_card_le (m:=(P-C c).roots)).trans
    ((card_roots' _).trans ((le_of_eq natDegree_sub_C).trans deg)))

theorem collisions [CharP K p] (hp : 0<p) (E x : ℕ → K) (inj : Set.InjOn x (range m))
    (P : K[X]) (ne : P≠0) (base : P.eval 0=0) (deg : P.natDegree≤D)
    (Y Y' f g : ℕ → ℕ) (U V : Finset ℕ) (a : U.card≤t) (b : V.card≤t)
    (left : ∀ i ∈ range m,i∉U → f i=splitAt Q n (Y i))
    (right : ∀ i ∈ range m,i∉V → g i=splitAt Q n (Y' i))
    (row : ∀ i ∈ range m,P.eval (x i)=
      rho p e E (splitAt Q w (Y i))-rho p e E (splitAt Q w (Y' i)))
    (hq : 0<Q) (hn : 0<n) (hw : 0<w) (dvd : p^e∣w) (z : ℕ) :
    n*(hits m n z f g).card≤2*t*n+2^(e-1)*D*(3*n+2*w) := by
  classical
  let S := hits m n z f g \ (U ∪ V)
  have sub : S⊆range m := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1
  have find (i : ℕ) (h : i∈S) :
      ∃ J : ℤ,inside n w z J ∧ ∃ c : Signs e,
        P.eval (x i)=rho p e E ((J%(p^e:ℕ)).toNat)+shifts e E c := by
    obtain ⟨hit,off⟩ := mem_sdiff.mp h
    obtain ⟨hi,d⟩ := mem_filter.mp hit
    rw [left i hi (fun u => off (mem_union_left _ u)),right i hi (fun v => off (mem_union_right _ v))] at d
    obtain ⟨J,l,r⟩ := window hq hn hw (pow_pos hp e) dvd d
    rw [row i hi]
    exact ⟨J,l,borrow hp E r⟩
  choose! J j using find
  let I := S.image J
  have size := width (w:=w) (z:=z) hn I (by intro r hr;obtain ⟨i,h,rfl⟩ := mem_image.mp hr;exact (j i h).1)
  let B := I ×ˢ (univ : Finset (Signs e))
  let val := fun a : ℤ × Signs e => rho p e E ((a.1%(p^e:ℕ)).toNat)+shifts e E a.2
  let T := fun a => (range m).filter (fun i => P.eval (x i)=val a)
  have cover : S⊆B.biUnion T := by
    intro i h
    obtain ⟨c,l⟩ := (j i h).2
    exact mem_biUnion.mpr ⟨(J i,c),mem_product.mpr ⟨mem_image_of_mem _ h,mem_univ _⟩,mem_filter.mpr ⟨sub h,l⟩⟩
  have bound : S.card≤I.card*2^(e-1)*D := by
    apply (card_le_card cover).trans
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun a _ => level x inj P ne base deg (val a))).trans
    simp [B]
  have h : (hits m n z f g).card≤2*t+I.card*2^(e-1)*D := by
    have l := card_le_card (show hits m n z f g ⊆ (U ∪ V) ∪ S by
      intro i hi;exact mem_union.mpr (or_iff_not_imp_left.mpr (fun u => mem_sdiff.mpr ⟨hi,u⟩)))
    have k := l.trans (card_union_le _ _)
    have := card_union_le U V
    omega
  apply (Nat.mul_le_mul_left _ h).trans
  rw [show n*(2*t+I.card*2^(e-1)*D)=2*t*n+2^(e-1)*D*(n*I.card) by ring]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ size) _
end Sq124

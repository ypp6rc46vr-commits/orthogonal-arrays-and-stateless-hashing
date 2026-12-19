import Check119.Sq124Rows
import Check119.Sq124Hits
namespace Sq124
open Finset Matrix Polynomial StocLaw119
open Single124 (Seed)
variable {Q A t L m : ℕ} {K : Type} [Field K]

structure Codec (K : Type) [Field K] (Q A t L : ℕ) where
  low : (Fin t → Fin Q) → Fin (L+2) → Fin t → K
  unique : Function.Injective low
  T : Seed Q A t → Fin (L+2) → K[X]
  hi : Seed Q A t → Fin (L+2) → K → K
  expand : ∀ a r v,(T a r).eval v=hi a r v + v*∑ j : Fin t,low a.2 r j*v^j.val
  tail : ∀ u p p' (r : Fin (L+2)),L≤r.val → hi (u,p) r=hi (u,p') r
  front : ∀ u p p', (∀ r : Fin (L+2),L≤r.val → low p r=low p' r) →
    hi (u,p)=hi (u,p')

theorem triangular (C : Codec K Q A t L) (x : ℕ → K)
    (nz : ∀ i ∈ range m,x i≠0) (inj : Set.InjOn x (range m))
    (Y : Seed Q A t → ℕ → ℕ) (ltQ : ∀ a i,i∈range m → Y a i<Q)
    (read : ∀ a a' i,i∈range m → Y a i=Y a' i →
      ∀ r,(C.T a r).eval (x i)=(C.T a' r).eval (x i))
    (u : Fin t → Fin A) {S : Finset ℕ} (sub : S ⊆ range m) (size : S.card=t) :
    Function.Bijective (fun (p : Fin t → Fin Q) (i : ↥S) =>
      (⟨Y (u,p) i.val, ltQ _ _ (sub i.property)⟩ : Fin Q)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [size]⟩
  intro p p' e
  let a := S.orderIsoOfFin size
  have h : Function.Injective (fun j => x (a j).val) := by
    intro i j he
    exact a.injective (Subtype.ext (inj (sub (a i).property) (sub (a j).property) he))
  have row (r : Fin (L+2)) (hh : C.hi (u,p) r=C.hi (u,p') r) :
      C.low p r=C.low p' r := by
    have z : (fun j => C.low p r j-C.low p' r j)=0 := by
      apply eq_zero_of_forall_index_sum_mul_pow_eq_zero h
      intro i
      have l := read (u,p) (u,p') _ (sub (a i).property) (congrArg Fin.val (congrFun e (a i))) r
      rw [C.expand,C.expand,hh] at l
      simp only [sub_mul,sum_sub_distrib]
      exact sub_eq_zero.mpr (mul_left_cancel₀ (nz _ (sub (a i).property)) (add_left_cancel l))
    funext i
    exact sub_eq_zero.mp (congrFun z i)
  have eq := C.front u p p' (fun r hr => row r (C.tail u p p' r hr))
  exact C.unique (funext (fun r => row r (congrFun eq r)))

theorem rawLaw (C : Codec K Q A t L) (x : ℕ → K)
    (nz : ∀ i ∈ range m,x i≠0) (inj : Set.InjOn x (range m))
    (Y : Seed Q A t → ℕ → ℕ) (ltQ : ∀ a i,i∈range m → Y a i<Q)
    (read : ∀ a a' i,i∈range m → Y a i=Y a' i →
      ∀ r,(C.T a r).eval (x i)=(C.T a' r).eval (x i))
    (hq : 0<Q) (len : t≤m) {J : Finset ℕ} (sub : J ⊆ range m) (small : J.card≤t) :
    Uniform Y J := by
  intro u f
  obtain ⟨S,js,sm,st⟩ := exists_subsuperset_card_eq sub small (by simpa using len)
  let g (i : ℕ) (b : ℕ) := if i ∈ J then f i b else 1
  let e := Equiv.ofBijective _ (triangular C x nz inj Y ltQ read u sm st)
  have a (p : Fin t → Fin Q) :
      (∏ i ∈ J,f i (Y (u,p) i))=∏ i : ↥S,g i.val (Y (u,p) i.val) := by
    rw [prod_coe_sort S (fun i => g i (Y (u,p) i))]
    simp only [g,← prod_filter]
    rw [show S.filter (· ∈ J)=J by ext i;simp;exact fun h => js h]
  unfold avg
  simp_rw [a]
  rw [Fintype.sum_equiv e (fun p => ∏ i : ↥S,g i.val (Y (u,p) i.val))
    (fun z => ∏ i : ↥S, g i.val (z i).val) (fun _ => rfl),
    ← Fintype.prod_sum (fun i : ↥S => fun b : Fin Q => g i.val b.val),
    prod_coe_sort S (fun i => ∑ b : Fin Q,g i b.val)]
  simp_rw [show ∀ i,(∑ b : Fin Q,g i b.val)=∑ b ∈ range Q,g i b from fun i => Fin.sum_univ_eq_sum_range (g i) Q]
  have k : (∏ i ∈ S, ((∑ b ∈ range Q,g i b) / (Q:ℚ))) =
      ∏ i ∈ J, ((∑ b ∈ range Q,f i b) / (Q:ℚ)) := by
    rw [← prod_subset js (f:=fun i => ((∑ b ∈ range Q,g i b) / (Q:ℚ))) (by
      intro i _ hi
      simp [g,hi,div_self (by positivity : (Q:ℚ)≠0)])]
    exact prod_congr rfl fun i hi => by simp [g,hi]
  rw [prod_div_distrib,prod_const,st] at k
  exact k
end Sq124

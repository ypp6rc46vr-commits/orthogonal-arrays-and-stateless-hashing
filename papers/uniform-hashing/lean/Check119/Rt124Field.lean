import Check119.StocPolynomial
import Check119.Single124Projection
namespace Rt124
open Finset StocLaw119 Matrix
variable {K : Type} [Field K] [Fintype K] {q m A t R : ℕ}

/- u is kept in its original digit order, including all post-scan digits. -/
variable (e : ℕ) (I : Fin R ↪ K) [NeZero R]

def high (u : Fin t → Fin A) (x : K) :=
  x^2*((x^e)^(3*t)+ ∑ j : Fin t, (I ⟨(u j).val%R,Nat.mod_lt _ (NeZero.pos R)⟩ * (x^e)^(t+2*j.val) +
    I ⟨((u j).val/R)%R,Nat.mod_lt _ (NeZero.pos R)⟩ * (x^e)^(t+2*j.val+1)))

def T (ι : Fin q ≃ K) (u : Fin t → Fin A) (p : Fin t → Fin q) (x : K) :=
  high e I u x + x^2*∑ j : Fin t,ι (p j)*(x^e)^j.val

theorem interp (ι : Fin q ≃ K) (u : Fin t → Fin A) (x : ℕ → K)
    {J : Finset ℕ} (size : J.card=t) (nz : ∀ i ∈ J,x i≠0) (inj : Set.InjOn (fun i => x i ^ e) J) :
    Function.Bijective (fun (p : Fin t → Fin q) (i : ↥J) => T e I ι u p (x i.val)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [size,← Fintype.card_congr ι]⟩
  intro p r eqv
  let a := J.orderIsoOfFin size
  have h : Function.Injective (fun j => x (a j).val^e) := by
    intro i j eq
    exact a.injective (Subtype.ext (inj (a i).property (a j).property eq))
  have z : (fun j => ι (p j)-ι (r j))=0 := by
    apply eq_zero_of_forall_index_sum_mul_pow_eq_zero h
    intro i
    simp only [sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (mul_left_cancel₀ (pow_ne_zero 2 (nz _ (a i).property)) (add_left_cancel (congrFun eqv (a i))))
  funext j
  exact ι.injective (sub_eq_zero.mp (congrFun z j))

theorem conditional (ι : Fin q ≃ K) (u : Fin t → Fin A) (x : ℕ → K)
    {J : Finset ℕ} (sub : J ⊆ range m) (small : J.card≤t) (len : t≤m) (nz : ∀ i ∈ range m,x i≠0)
    (inj : Set.InjOn (fun i => x i ^ e) (range m))
    (f : ℕ → K → ℚ) :
    avg q t (fun p => ∏ i ∈ J,f i (T e I ι u p (x i))) =
      ∏ i ∈ J, ((∑ b : K,f i b) / (q:ℚ)) := by
  obtain ⟨S,js,sm,st⟩ := exists_subsuperset_card_eq sub small (by simpa using len)
  let g (i : ℕ) (b : K) := if i ∈ J then f i b else 1
  let enc := Equiv.ofBijective _ (interp e I ι u x st (fun i hi => nz i (sm hi)) (inj.mono sm))
  have a (p : Fin t → Fin q) :
      (∏ i ∈ J,f i (T e I ι u p (x i)))=∏ i : ↥S,g i.val (T e I ι u p (x i.val)) := by
    rw [prod_coe_sort S (fun i => g i (T e I ι u p (x i)))]
    simp only [g,← prod_filter]
    rw [show S.filter (· ∈ J)=J by ext i;simp;exact fun h => js h]
  have hq : 0<q := Nat.zero_lt_of_lt (ι.symm 0).isLt
  unfold avg
  simp_rw [a]
  rw [Fintype.sum_equiv enc (fun p => ∏ i : ↥S,g i.val (T e I ι u p (x i.val))) (fun z => ∏ i : ↥S, g i.val (z i)) (fun _ => rfl),
    ← Fintype.prod_sum (fun i : ↥S => g i.val),prod_coe_sort S (fun i => ∑ b : K,g i b)]
  have b : (∏ i ∈ S, ((∑ b : K,g i b) / (q:ℚ))) =
      ∏ i ∈ J, ((∑ b : K,f i b) / (q:ℚ)) := by
    rw [← prod_subset js (f:=fun i => ((∑ b : K,g i b) / (q:ℚ))) (by
      intro i _ hi
      simp [g,hi,← Fintype.card_congr ι,div_self (by positivity : (q:ℚ)≠0)])]
    exact prod_congr rfl fun i hi => by simp [g,hi]
  rw [prod_div_distrib,prod_const,st] at b
  exact b
end Rt124

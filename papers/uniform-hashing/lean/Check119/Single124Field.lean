import Check119.StocPolynomial
namespace Single124
open Finset StocLaw119 Matrix
variable {K : Type} [Field K] [Fintype K] {q m A t : ℕ}

/- u is kept in its original digit order, including all post-scan digits. -/
def high (ι : Fin q ≃ K) (u : Fin t → Fin A) (x : K) :=
  x^(21*t)+x+ ∑ j : Fin t, (ι ⟨(u j).val%q,Nat.mod_lt _ (Nat.zero_lt_of_lt (ι.symm 0).isLt)⟩ * x^(7*(t+2*j.val)) +
    ι ⟨((u j).val/q)%q,Nat.mod_lt _ (Nat.zero_lt_of_lt (ι.symm 0).isLt)⟩ * x^(7*(t+2*j.val+1)))

def T (ι : Fin q ≃ K) (u : Fin t → Fin A) (p : Fin t → Fin q) (x : K) :=
  high ι u x + ∑ j : Fin t,ι (p j)*(x^7)^j.val

theorem interp (ι : Fin q ≃ K) (u : Fin t → Fin A) (x : ℕ → K)
    {J : Finset ℕ} (size : J.card=t) (inj : Set.InjOn (fun i => x i ^ 7) J) :
    Function.Bijective (fun (p : Fin t → Fin q) (i : ↥J) => T ι u p (x i.val)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [size,← Fintype.card_congr ι]⟩
  intro p r e
  let a := J.orderIsoOfFin size
  have h : Function.Injective (fun j => x (a j).val^7) := by
    intro i j eq
    exact a.injective (Subtype.ext (inj (a i).property (a j).property eq))
  have z : (fun j => ι (p j)-ι (r j))=0 := by
    apply eq_zero_of_forall_index_sum_mul_pow_eq_zero h
    intro i
    simp only [sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (add_left_cancel (congrFun e (a i)))
  funext j
  exact ι.injective (sub_eq_zero.mp (congrFun z j))

theorem conditional (ι : Fin q ≃ K) (u : Fin t → Fin A) (x : ℕ → K)
    {J : Finset ℕ} (sub : J ⊆ range m) (small : J.card≤t) (len : t≤m)
    (inj : Set.InjOn (fun i => x i ^ 7) (range m))
    (f : ℕ → K → ℚ) :
    avg q t (fun p => ∏ i ∈ J,f i (T ι u p (x i))) =
      ∏ i ∈ J, ((∑ b : K,f i b) / (q:ℚ)) := by
  obtain ⟨S,js,sm,st⟩ := exists_subsuperset_card_eq sub small (by simpa using len)
  let g (i : ℕ) (b : K) := if i ∈ J then f i b else 1
  let e := Equiv.ofBijective _ (interp ι u x st (inj.mono sm))
  have a (p : Fin t → Fin q) :
      (∏ i ∈ J,f i (T ι u p (x i)))=∏ i : ↥S,g i.val (T ι u p (x i.val)) := by
    rw [prod_coe_sort S (fun i => g i (T ι u p (x i)))]
    simp only [g,← prod_filter]
    rw [show S.filter (· ∈ J)=J by ext i;simp;exact fun h => js h]
  have hq : 0<q := Nat.zero_lt_of_lt (ι.symm 0).isLt
  unfold avg
  simp_rw [a]
  rw [Fintype.sum_equiv e (fun p => ∏ i : ↥S,g i.val (T ι u p (x i.val))) (fun z => ∏ i : ↥S, g i.val (z i)) (fun _ => rfl),
    ← Fintype.prod_sum (fun i : ↥S => g i.val),prod_coe_sort S (fun i => ∑ b : K,g i b)]
  have b : (∏ i ∈ S, ((∑ b : K,g i b) / (q:ℚ))) =
      ∏ i ∈ J, ((∑ b : K,f i b) / (q:ℚ)) := by
    rw [← prod_subset js (f:=fun i => ((∑ b : K,g i b) / (q:ℚ))) (by
      intro i _ hi
      simp [g,hi,← Fintype.card_congr ι,div_self (by positivity : (q:ℚ)≠0)])]
    exact prod_congr rfl fun i hi => by simp [g,hi]
  rw [prod_div_distrib,prod_const,st] at b
  exact b
end Single124

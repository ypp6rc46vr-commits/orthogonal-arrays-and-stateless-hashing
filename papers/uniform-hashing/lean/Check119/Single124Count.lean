import Check119.Single124Scan
namespace Single124
open StocLaw119 Finset
variable {m t A q : ℕ} [NeZero A]

theorem count (ha : m*5≤A) (size : A=q+5)
    (H Z : Finset ℕ) (sub : H ∪ Z ⊆ range m) (dis : Disjoint H Z)
    (small : H.card+Z.card≤t) (y : ℕ → Fin 5) :
    (univ.filter (fun z : Fin t → Fin A =>
      ∀ i ∈ H ∪ Z,state m z i=if i∈H then some (1+(y i).val) else none)).card =
      q^Z.card*A^(t-(H.card+Z.card)) := by
  let w (i : ℕ) : Option ℕ := if i∈H then some (1+(y i).val) else none
  let g (i : ℕ) (x : Option ℕ) : ℚ := if i∈H ∪ Z → x=w i then 1 else 0
  have off : ∀ i ∈ range m,i ∉ H ∪ Z → ∀ x,g i x=1 := by
    intro i _ h x; simp only [g,h,false_implies,if_true]
  have d := scan ha sub ((card_union_of_disjoint dis).le.trans small) g off
  let v := fun i => (∑ c ∈ range 5,g i (some (1+c))) / (A:ℚ) + (1-5/(A:ℚ))*g i none
  have a : (∏ i ∈ H,v i)=(1/(A:ℚ))^H.card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    simp [v,g,w,hi]
  have nz : (A:ℚ)≠0 := by exact_mod_cast NeZero.ne A
  have b : (∏ i ∈ Z,v i)=((q:ℚ)/A)^Z.card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    have notin := disjoint_left.mp dis.symm hi
    simp [v,g,w,hi,notin]
    have e : (A:ℚ)=q+5 := by exact_mod_cast size
    field_simp
    linarith
  let V := (univ.filter (fun z : Fin t → Fin A => ∀ i ∈ H ∪ Z,state m z i=w i))
  have c : (∑ z : Fin t → Fin A,∏ i ∈ range m,g i (state m z i))=(V.card:ℚ) := by
    have iff (z : Fin t → Fin A) :
        (∀ i∈range m, i ∈ H ∪ Z → state m z i=w i) ↔ ∀ i ∈ H ∪ Z,state m z i=w i :=
      ⟨fun h i hi => h i (sub hi) hi,fun h i _ hi => h i hi⟩
    simp only [g,prod_boole,iff]
    rw [← sum_filter]
    simp [V]
  change _ = ∏ i ∈ H ∪ Z,v i at d
  rw [avg,c,prod_union dis,a,b,div_pow,div_pow,one_pow,div_mul_div_comm,one_mul,← pow_add] at d
  have z := (div_eq_div_iff (pow_ne_zero _ nz) (pow_ne_zero _ nz)).mp d
  have res : (V.card:ℚ)=q^Z.card*(A:ℚ)^(t-(H.card+Z.card)) := by
    apply mul_right_cancel₀ (pow_ne_zero (H.card+Z.card) nz)
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel small]
    exact z
  change V.card=_
  exact_mod_cast res
end Single124
